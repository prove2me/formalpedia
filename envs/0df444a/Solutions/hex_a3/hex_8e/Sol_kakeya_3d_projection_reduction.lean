-- Prove2me | solution 1 for kakeya_3d_projection_reduction
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-19T04:41:38.274015+00:00
-- url     : https://prove2.me/submissions/f17a3537-d83b-4d53-83aa-0c11f575b730

import Mathlib

open MeasureTheory Metric

theorem solution
    (h1 : ∀ S : Set (EuclideanSpace ℝ (Fin 2)),
      (∀ v, ‖v‖ = 1 → ∃ a, affineSegment ℝ a (a + v) ⊆ S) → dimH S = 2)
    (h2 : ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ v, ‖v‖ = 1 → ∃ a, affineSegment ℝ a (a + v) ⊆ S) →
      ∀ s : ENNReal, 2 < s → s < 3 → s ≤ dimH S) :
    ∀ S : Set (EuclideanSpace ℝ (Fin 3)),
      (∀ v, ‖v‖ = 1 → ∃ a, affineSegment ℝ a (a + v) ⊆ S) → dimH S = 3 := by
  let proj : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun x => !₂[x 0, x 1]
  let lift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := fun v => !₂[v 0, v 1, 0]
  have proj_lip : LipschitzWith 1 proj := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp [Fin.sum_univ_two, Fin.sum_univ_three, proj]
    have := sq_nonneg (u 2 - v 2)
    nlinarith [sq_abs (u 0 - v 0), sq_abs (u 1 - v 1), sq_abs (u 2 - v 2)]
  have norm_lift : ∀ v : EuclideanSpace ℝ (Fin 2), ‖lift v‖ = ‖v‖ := by
    intro v
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Fin.sum_univ_three, lift]
  have proj_add : ∀ x y : EuclideanSpace ℝ (Fin 3), proj (x + y) = proj x + proj y := by
    intro x y
    ext i; fin_cases i <;> simp [proj]
  have isKakeya_proj : ∀ {S : Set (EuclideanSpace ℝ (Fin 3))},
      (∀ v, ‖v‖ = 1 → ∃ a, affineSegment ℝ a (a + v) ⊆ S) →
      (∀ v, ‖v‖ = 1 → ∃ a, affineSegment ℝ a (a + v) ⊆ proj '' S) := by
    intro S hS v hv
    obtain ⟨a, ha⟩ := hS (lift v) (by rw [norm_lift]; exact hv)
    refine ⟨proj a, ?_⟩
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hmem := ha ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨_, hmem, ?_⟩
    simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, proj_add]
    ext i; fin_cases i <;> simp [proj, lift]
  intro S hS
  have hle : dimH S ≤ (3 : ENNReal) := by
    calc dimH S
        ≤ dimH (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) := dimH_mono (Set.subset_univ S)
      _ = (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ENNReal) :=
          Real.dimH_univ_eq_finrank (EuclideanSpace ℝ (Fin 3))
      _ = (3 : ENNReal) := by simp
  have hlow : (2 : ENNReal) ≤ dimH S := by
    have h2' := h1 (proj '' S) (isKakeya_proj hS)
    have := proj_lip.dimH_image_le S
    rw [h2'] at this
    simpa using this
  refine le_antisymm hle ?_
  refine le_of_forall_lt_imp_le_of_dense fun s hs => ?_
  rcases le_or_gt s 2 with h | h
  · exact h.trans hlow
  · exact h2 S hS s h hs
