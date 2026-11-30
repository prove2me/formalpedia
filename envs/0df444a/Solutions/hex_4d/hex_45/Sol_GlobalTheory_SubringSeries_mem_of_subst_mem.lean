-- Prove2me | solution 1 for GlobalTheory.SubringSeries.mem_of_subst_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:54:15.206813+00:00
-- url     : https://prove2.me/submissions/fd422d6a-9fb8-4592-9550-3fcd91e96668

import Mathlib
import Definitions.hex_9f.hex_8d.Def_Formalism_FormalGroupWitt_FormalGroupWittProofs_EqSingleOfDegreeEqOne
import Definitions.hex_b9.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LogSubstExpSubOne
import Theorems.hex_09.hex_b8.Thm_GlobalTheory_SubringSeries_hasOrd_subst_sub
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_39.hex_8b.Thm_Formalism_FG_InjVAux_hasOrd_one_of_cc
import Theorems.hex_75.hex_6d.Thm_Formalism_FG_InjVAux_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubringSeries
open MvPowerSeries Formalism.FG.InjVAux
variable {K : Type} [Field K] {κ : Type}
variable {A : Subring K}
namespace GlobalTheory.SubringSeries
theorem _root_.solution {f : PowerSeries K} (h1 : PowerSeries.coeff 1 f = 1)
    (T : AddSubgroup (MvPowerSeries κ K))
    (hT : ∀ P ∈ intS A κ, constantCoeff P = 0 → f.subst P ∈ T)
    (hlow : ∀ D ∈ T, ∀ N, HasOrd (N + 1) D → ∀ n : κ →₀ ℕ, n.degree = N + 1 → coeff n D ∈ A)
    {t : MvPowerSeries κ K} (ht : constantCoeff t = 0) (hf : f.subst t ∈ T) : t ∈ intS A κ := by
  have main : ∀ N, ∀ n : κ →₀ ℕ, n.degree < N + 1 → coeff n t ∈ A := by
    intro N
    induction N with
    | zero => intro n hn; rw [hasOrd_one_of_cc ht n hn]; exact A.zero_mem
    | succ N ih =>
      intro n hn
      rcases (Nat.lt_succ_iff_lt_or_eq.1 hn) with hlt | heq
      · exact ih n hlt
      obtain ⟨P, hP⟩ : ∃ P : MvPowerSeries κ K, ∀ m, coeff m P = if m.degree < N + 1 then coeff m t else 0 :=
        ⟨fun m => if m.degree < N + 1 then coeff m t else 0, fun _ => rfl⟩
      have hPA : P ∈ intS A κ := fun m => by
        rw [hP]; split_ifs with h
        exacts [ih m h, A.zero_mem]
      have hP0 : constantCoeff P = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, hP, coeff_zero_eq_constantCoeff_apply, ht, ite_self]
      have ho : HasOrd (N + 1) (t - P) := fun m hm => by rw [map_sub, hP, if_pos hm, sub_self]
      have h2 := hasOrd_subst_sub h1 ht hP0 ho
      have h3 : HasOrd (N + 1) (f.subst t - f.subst P) := by
        have := (h2.mono (Nat.le_succ _)).add ho
        rwa [sub_add_cancel] at this
      have h4 := hlow _ (T.sub_mem hf (hT P hPA hP0)) N h3 n heq
      have h5 := h2 n hn
      rw [map_sub, sub_eq_zero] at h5
      rw [h5, map_sub, hP, if_neg (by omega), sub_zero] at h4
      exact h4
  exact fun n => main n.degree n (Nat.lt_succ_self _)
end GlobalTheory.SubringSeries
