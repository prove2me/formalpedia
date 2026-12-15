-- Prove2me | solution 1 for ShapeSOS.ConvexConsistency.hessian_perturbation
-- status  : ACCEPTED   (disprove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:48:42.691529+00:00
-- url     : https://prove2.me/submissions/7ef9fd95-1582-4ac8-937a-ca81b2f5cea9

import Definitions.hex_ce.hex_b4.Def_ShapeSOS_ConvexConsistency_Algebra

set_option autoImplicit false
open Filter MeasureTheory
open scoped BigOperators Topology MeasureTheory
open ShapeSOS.ConvexConsistency MvPolynomial

lemma theta11 : theta 1 1 = (X 0 : Poly 1) ^ 2 := by
  unfold theta
  simp [Finset.sum_filter]

lemma eval_key :
    eval (Sum.elim (fun _ => (2:ℝ)) (fun _ => (1:ℝ)))
      (jointQuadratic (RobustPMI.Hierarchy.hessian (theta 1 1)) - phi 1 1) = -3 := by
  rw [theta11]
  have h2 : ((2 : Poly 1)) = C 2 := rfl
  simp [jointQuadratic, phi, RobustPMI.Hierarchy.hessian, pderiv_X, h2]
  norm_num

theorem solution : ¬ (∀ (n : ℕ) (hn : 0 < n) (d : ℕ) (hd : 1 ≤ d),
    RobustPMI.Hierarchy.IsSOSPoly
      (jointQuadratic (RobustPMI.Hierarchy.hessian (theta n d)) - phi n d)) := by
  intro h
  obtain ⟨t, g, hg⟩ := h 1 one_pos 1 le_rfl
  have h1 := congrArg (eval (Sum.elim (fun _ => (2:ℝ)) (fun _ => (1:ℝ)))) hg
  rw [eval_key] at h1
  have : 0 ≤ eval (Sum.elim (fun _ => (2:ℝ)) (fun _ => (1:ℝ))) (∑ i, g i ^ 2) := by
    rw [map_sum]; exact Finset.sum_nonneg (fun i _ => by rw [map_pow]; positivity)
  linarith
