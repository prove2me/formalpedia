-- Prove2me | solution 1 for GlobalTheory.Harm.exists_eval_blockPoly_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:07:17.329306+00:00
-- url     : https://prove2.me/submissions/7d049c76-b656-40b1-a93f-6854a09b22f1

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsHarmonicProdOfDisjointColumns

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q n : ℕ} {κ κ' : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype T] (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (col : T → (i : Fin p) → Fin (i.val + 1) → κ) (col' : T → (i : Fin q) → Fin (i.val + 1) → κ)
    (h : ∀ t i j a b, c t i ≠ 0 → c t j ≠ 0 → col t i a = col t j b → a.val = b.val)
    (h' : ∀ t i j a b, c' t i ≠ 0 → c' t j ≠ 0 → col' t i a = col' t j b → a.val = b.val) :
    ∃ z : Var T p q κ → R, (∀ v, z v = 0 ∨ z v = 1) ∧ eval z (blockPoly R c c' col col') = 1 := by
  classical
  refine ⟨fun v => match v with
    | (t, Sum.inl r, k) => if ∃ i a, c t i ≠ 0 ∧ col t i a = k ∧ a.val = r.val then 1 else 0
    | (t, Sum.inr r, k) => if ∃ i a, c' t i ≠ 0 ∧ col' t i a = k ∧ a.val = r.val then 1 else 0,
    ?_, ?_⟩
  · rintro ⟨t, r | r, k⟩ <;> dsimp only <;> split_ifs <;> simp
  simp only [blockPoly, map_prod, map_mul, map_pow]
  refine Finset.prod_eq_one fun t _ => ?_
  rw [Finset.prod_eq_one, Finset.prod_eq_one, mul_one]
  · intro i _
    by_cases hc : c' t i = 0
    · rw [hc, pow_zero]
    rw [RingHom.map_det]
    refine (congrArg (fun A => det A ^ c' t i) (?_ : _ = (1 : Matrix _ _ R))).trans (by simp)
    ext a b
    simp only [RingHom.mapMatrix_apply, map_apply, of_apply, eval_X, Matrix.one_apply]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨j, a', hj, e, e'⟩
      exact Fin.ext (e'.symm.trans (h' _ _ _ _ _ hj hc e))
    · rintro rfl; exact ⟨i, a, hc, rfl, rfl⟩
  · intro i _
    by_cases hc : c t i = 0
    · rw [hc, pow_zero]
    rw [RingHom.map_det]
    refine (congrArg (fun A => det A ^ c t i) (?_ : _ = (1 : Matrix _ _ R))).trans (by simp)
    ext a b
    simp only [RingHom.mapMatrix_apply, map_apply, of_apply, eval_X, Matrix.one_apply]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨j, a', hj, e, e'⟩
      exact Fin.ext (e'.symm.trans (h _ _ _ _ _ hj hc e))
    · rintro rfl; exact ⟨i, a, hc, rfl, rfl⟩
end GlobalTheory.Harm
