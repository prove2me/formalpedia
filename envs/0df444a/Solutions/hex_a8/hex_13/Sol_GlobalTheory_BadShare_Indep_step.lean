-- Prove2me | solution 1 for GlobalTheory.BadShare.Indep.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:35:16.01141+00:00
-- url     : https://prove2.me/submissions/caad21a4-6b65-47f0-9d29-288b13c09820

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependent
import Theorems.hex_5c.hex_4e.Thm_GlobalTheory_BadShare_Indep_rowUp_inv
import Theorems.hex_26.hex_42.Thm_GlobalTheory_BadShare_Indep_act_colElt
import Theorems.hex_ce.hex_af.Thm_GlobalTheory_BadShare_Indep_sum_char

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.Indep
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.Indep
theorem _root_.solution {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (GG g N) M) (L : Lev g N)
    (hL : L.sharp = false) (x : M) (hx : ∀ u, IsUp g N u → ρ u x = L.chi u • x) (k : ℕ) (hk : k + 1 < N)
    (φ : GG g N → ℂ) (hφ : ∀ h, φ h ≠ 0 → RowUp (k + 1) h) (hs : ∑ h, φ h • ρ h x = 0) :
    ∑ h, (if RowUp k h then φ h else 0) • ρ h x = 0 := by
  let m : Fin N := ⟨k, by omega⟩
  let n : Fin N := ⟨k + 1, hk⟩
  let tr : (Fin N → ZMod g) → Fin N → ZMod g := fun v c => if c < n then v c else 0
  have htr : ∀ v c, n ≤ c → tr v c = 0 := fun v c hc => if_neg (not_lt.2 hc)
  let d : GG g N → Fin N → ZMod g := fun h c =>
    if c < n then (L.co m : ZMod g) * ((h⁻¹).val m c - if m = c then 1 else 0) else 0
  have hmn : m < n := by simp [m, n, Fin.lt_def]
  have h1 : ∀ (v : Fin N → ZMod g) (h : GG g N),
      L.ψ (-((L.co m : ZMod g) * v m)) • ρ (colElt n (tr v) (htr v n le_rfl)) (φ h • ρ h x) =
        L.ψ (∑ c, d h c * v c) • φ h • ρ h x := by
    intro v h
    by_cases h0 : φ h = 0
    · simp [h0]
    rw [map_smul, act_colElt ρ L hL x hx m n rfl (tr v) (htr v) h (hφ h h0), smul_comm (φ h), smul_smul,
      ← AddChar.map_add_eq_mul]
    congr 2
    have : v m = ∑ c, (if m = c then 1 else 0) * tr v c := by
      rw [Finset.sum_eq_single m]
      · simp [tr, hmn]
      · intro b _ hb; simp [hb.symm]
      · simp
    rw [this, neg_add_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [d, tr]
    split_ifs <;> ring
  have h2 : ∀ h : GG g N, (∑ v : Fin N → ZMod g, L.ψ (∑ c, d h c * v c)) • φ h • ρ h x =
      (Fintype.card (Fin N → ZMod g) : ℂ) • (if RowUp k h then φ h else 0) • ρ h x := by
    intro h
    by_cases h0 : φ h = 0
    · simp [h0]
    by_cases hR : RowUp k h
    · have Hi := rowUp_inv _ _ hR m le_rfl
      have : d h = 0 := by
        funext c
        simp only [d]
        split_ifs with a b
        · subst b; rw [Hi.1]; simp
        · rw [Hi.2 c (by
            have : (m : ℕ) ≠ c := fun e => b (Fin.ext e)
            simp only [Fin.lt_def, m, n] at a this ⊢; omega)]
          simp
        · rfl
      simp [this, hR]
    · rw [if_neg hR, sum_char L.ψ L.hψ]
      · simp
      · intro hd
        apply hR
        have Hi := rowUp_inv _ _ (hφ h h0)
        have hrow : ∀ c, c < n → (h⁻¹).val m c = if m = c then 1 else 0 := by
          intro c hc
          have := congrFun hd c
          simp only [d, if_pos hc, Pi.zero_apply] at this
          exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (L.co m).ne_zero)
        have : RowUp k h⁻¹ := by
          intro a ha
          rcases ha.eq_or_lt with e | e
          · have : a = m := Fin.ext e.symm
            subst this
            refine ⟨by rw [hrow _ hmn]; simp, fun b hb => ?_⟩
            rw [hrow _ (hb.trans hmn)]; simp [hb.ne']
          · exact Hi a e
        simpa using rowUp_inv _ _ this
  have h3 : ∑ v : Fin N → ZMod g,
      L.ψ (-((L.co m : ZMod g) * v m)) • ρ (colElt n (tr v) (htr v n le_rfl)) (∑ h, φ h • ρ h x) = 0 := by
    simp [hs]
  simp only [map_sum, Finset.smul_sum] at h3
  rw [Finset.sum_comm, Finset.sum_congr rfl fun h _ => ((Finset.sum_congr rfl fun v _ => h1 v h).trans (Finset.sum_smul.symm.trans (h2 h))), ← Finset.smul_sum] at h3
  exact (smul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
end GlobalTheory.BadShare.Indep
