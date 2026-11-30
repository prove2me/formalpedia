-- Prove2me | solution 1 for Formalism.ExponentWindows.E.XDivisibilityOfActions.uniq_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:39:31.703644+00:00
-- url     : https://prove2.me/submissions/3817ce82-425d-4b9f-a71b-dcef1a067040

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
import Theorems.hex_9e.hex_14.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hh_gr
import Theorems.hex_3d.hex_ba.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_hh_sm_pow_mono
import Theorems.hex_58.hex_09.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_lc_pow
import Theorems.hex_bf.hex_d3.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_mem_sm
import Theorems.hex_d1.hex_41.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_sm_le
import Theorems.hex_56.hex_18.Thm_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts_smul_mem_sm
import Theorems.hex_ab.hex_29.Thm_P2M_Formalism_ExponentWindows_E_IdempotentNormalFormsRhoFacts___lc_dca7a85df204


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open IdempotentNormalFormsRhoFacts GoodPlacesAlt XDivisibilityOfActions
open XDivisibilityOfActions
open XDivisibilityOfActions
open Formalism.ExponentWindows.E.XDivisibilityOfActions
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] (L : Lat B n V)
namespace Formalism.ExponentWindows.E.XDivisibilityOfActions
theorem _root_.solution {u₁ : O} (hE : B.GammaXUnitShape u₁) (h9 : L.P9) (c : ZMod n) {r : ℕ}
    (G₁ : Fin r → Fin r → PowerSeries O) (M : ℕ) (δ : Fin r → V)
    (h1 : ∀ m, δ m ∈ sm X (L.N c))
    (h2 : ∀ m, L.γ c (δ m) - (δ m + (X : PowerSeries O) • ∑ l, G₁ m l • δ l) ∈
      sm (X ^ M) (L.N c)) :
    ∃ K : ℕ, ∀ m, B.lc ^ K • δ m ∈ sm (X ^ M) (L.N c) := by
  obtain ⟨hu, hpow⟩ := hE
  have key : ∀ t, t ≤ M → ∃ K : ℕ, ∀ m, B.lc ^ K • δ m ∈ sm (X ^ t) (L.N c) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨0, fun m => mem_sm.2 ⟨δ m, sm_le _ _ (h1 m), by simp⟩⟩
    | succ t ih =>
      intro ht
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · exact ⟨0, fun m => by simpa using h1 m⟩
      obtain ⟨K, hK⟩ := ih (by omega)
      have hK' : ∀ m, ∃ x ∈ L.N c, (X : PowerSeries O) ^ t • x = B.lc ^ K • δ m :=
        fun m => mem_sm.1 (hK m)
      choose x hx hxe using hK'
      obtain ⟨ε, hε⟩ := hpow t ht0
      refine ⟨1 + padicValNat B.ℓ t + K, fun m => ?_⟩
      have a1 := hh_gr L hu h9 c t (hx m)
      have a2 : L.γ c ((X : PowerSeries O) ^ t • x m) - ((X : PowerSeries O) ^ t • x m +
          (X : PowerSeries O) • ∑ l, G₁ m l • (X : PowerSeries O) ^ t • x l) ∈
          sm (X ^ (t + 1)) (L.N c) := by
        have : L.γ c ((X : PowerSeries O) ^ t • x m) - ((X : PowerSeries O) ^ t • x m +
            (X : PowerSeries O) • ∑ l, G₁ m l • (X : PowerSeries O) ^ t • x l) =
            B.lc ^ K • (L.γ c (δ m) - (δ m + (X : PowerSeries O) • ∑ l, G₁ m l • δ l)) := by
          simp only [hxe]
          have hc : ∀ l, G₁ m l • B.lc ^ K • δ l = B.lc ^ K • G₁ m l • δ l :=
            fun l => smul_comm _ _ _
          simp only [hc]
          rw [γ_lc, smul_sub, smul_add, smul_comm (B.lc ^ K) X, ← Finset.smul_sum]
        rw [this]
        exact Submodule.smul_mem _ _ (hh_sm_pow_mono ht (h2 m))
      have a3 : (X : PowerSeries O) • ∑ l, G₁ m l • (X : PowerSeries O) ^ t • x l ∈
          sm (X ^ (t + 1)) (L.N c) := by
        have : (X : PowerSeries O) • ∑ l, G₁ m l • (X : PowerSeries O) ^ t • x l =
            (X : PowerSeries O) ^ (t + 1) • ∑ l, G₁ m l • x l := by
          rw [Finset.smul_sum, Finset.smul_sum]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [smul_smul, smul_smul, smul_smul]
          congr 1
          ring
        rw [this]
        exact smul_mem_sm _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hx l))
      have h3 : C (u₁ ^ t - 1) • (X : PowerSeries O) ^ t • x m ∈ sm (X ^ (t + 1)) (L.N c) := by
        have := Submodule.add_mem _ (Submodule.sub_mem _ a2 a1) a3
        convert this using 1
        rw [map_sub, map_one, sub_smul, one_smul]
        abel
      have h4 := Submodule.smul_mem _ (C ((ε⁻¹ : Oˣ) : O)) h3
      convert h4 using 1
      rw [hxe, hε, smul_smul, ← map_mul, ← mul_assoc, Units.inv_mul, one_mul, pow_add, mul_smul,
        lc_pow]
  exact key M le_rfl
end Formalism.ExponentWindows.E.XDivisibilityOfActions
