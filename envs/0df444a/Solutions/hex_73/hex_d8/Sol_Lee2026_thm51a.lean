-- Prove2me | solution 1 for Lee2026.thm51a
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:03:15.044128+00:00
-- url     : https://prove2.me/submissions/755f22fc-ceab-4792-9333-50462db378c9

import Definitions.hex_3c.hex_fa.Def_Lee2026_Defs
import Mathlib

open Lee2026 RealInnerProductSpace

private lemma weak_duality {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty)
    (c : EuclideanSpace ℝ (Fin n)) (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (h : EuclideanSpace ℝ (Fin d)) {v : EuclideanSpace ℝ (Fin d)} (hv : v ∈ orthant d)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))))
    (hfeas : Feasible E h x) :
    dualFun X0 hX0 c E h v ≤ ⟪c, x⟫ := by
  let m := X0.inf' hX0 (fun z => ⟪c, z⟫ - ⟪v, E z⟫)
  have hm_conv : ∀ z ∈ convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))),
      m ≤ ⟪c, z⟫ - ⟪v, E z⟫ := by
    intro z hz
    refine (convexHull_min (t := {z : EuclideanSpace ℝ (Fin n) | m ≤ ⟪c, z⟫ - ⟪v, E z⟫}) ?_ ?_) hz
    · intro w hw
      exact Finset.inf'_le (fun w => ⟪c, w⟫ - ⟪v, E w⟫) hw
    · intro z₁ hz₁ z₂ hz₂ a b ha hb hab
      change m ≤ ⟪c, a • z₁ + b • z₂⟫ - ⟪v, E (a • z₁ + b • z₂)⟫
      rw [map_add, map_smul, map_smul, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right]
      have h1 : a * m ≤ a * (⟪c, z₁⟫ - ⟪v, E z₁⟫) := mul_le_mul_of_nonneg_left hz₁ ha
      have h2 : b * m ≤ b * (⟪c, z₂⟫ - ⟪v, E z₂⟫) := mul_le_mul_of_nonneg_left hz₂ hb
      calc m = (a + b) * m := by rw [hab, one_mul]
        _ = a * m + b * m := by ring
        _ ≤ a * (⟪c, z₁⟫ - ⟪v, E z₁⟫) + b * (⟪c, z₂⟫ - ⟪v, E z₂⟫) := add_le_add h1 h2
        _ = a * ⟪c, z₁⟫ + b * ⟪c, z₂⟫ - (a * ⟪v, E z₁⟫ + b * ⟪v, E z₂⟫) := by ring
  have hmx := hm_conv x hx
  have h_inner_le : ⟪v, h⟫ - ⟪v, E x⟫ ≤ 0 := by
    rw [← inner_sub_right, PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ => ?_
    have hvi : 0 ≤ v i := hv i
    have hxi : (h - E x) i ≤ 0 := sub_nonpos.mpr (hfeas i)
    exact mul_nonpos_of_nonpos_of_nonneg hxi hvi
  unfold dualFun
  change ⟪v, h⟫ + m ≤ ⟪c, x⟫
  linarith

theorem solution {d n : ℕ} (X0 : Finset (EuclideanSpace ℝ (Fin n))) (hX0 : X0.Nonempty) (c : EuclideanSpace ℝ (Fin n))
    (E : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) (h : EuclideanSpace ℝ (Fin d))
    {xb : EuclideanSpace ℝ (Fin n)} (hxb : xb ∈ X0) (hfeas : Feasible E h xb) {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ orthant d)
    (hval : dualFun X0 hX0 c E h (slackZero (h - E xb) y) = ⟪c, xb⟫) :
    (∀ x ∈ convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))), Feasible E h x → ⟪c, xb⟫ ≤ ⟪c, x⟫) ∧
    (slackZero (h - E xb) y ∈ orthant d ∧
      ∀ u ∈ orthant d, dualFun X0 hX0 c E h u ≤ dualFun X0 hX0 c E h (slackZero (h - E xb) y)) := by
  have hu_orth : slackZero (h - E xb) y ∈ orthant d := by
    intro i
    simp only [slackZero, PiLp.toLp_apply]
    split_ifs
    · exact le_rfl
    · exact hy i
  refine ⟨?_, hu_orth, ?_⟩
  · intro x hx hfx
    rw [← hval]
    exact weak_duality X0 hX0 c E h hu_orth hx hfx
  · intro u hu
    rw [hval]
    exact weak_duality X0 hX0 c E h hu (subset_convexHull ℝ (X0 : Set (EuclideanSpace ℝ (Fin n))) hxb) hfeas

