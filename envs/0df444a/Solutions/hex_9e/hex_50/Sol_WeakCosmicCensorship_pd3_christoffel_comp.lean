-- Prove2me | solution 1 for WeakCosmicCensorship.pd3_christoffel_comp
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T11:09:33.281818+00:00
-- url     : https://prove2.me/submissions/3583afe3-27c2-4de3-b84e-f2b42434b5f8

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

lemma pd3_comp_aux (a : Fin 3) (φ : Coords → ℝ) (ι : Coords3 → Coords) (x : Coords3)
    (hφ : DifferentiableAt ℝ φ (ι x)) (hι : DifferentiableAt ℝ ι x) :
    pd3 a (fun y => φ (ι y)) x = ∑ A : Fin 4, pd A φ (ι x) * jac34 ι x A a := by
  have hsingle : ∀ A : Fin 4, (fun j : Fin 4 => if A = j then 1 else 0) = dir A := by
    intro A
    funext j
    by_cases hj : j = A
    · subst hj; simp [dir]
    · simp [dir, Ne.symm hj]
  have hfun : (fun y => φ (ι y)) = φ ∘ ι := rfl
  have hderiv : HasFDerivAt (φ ∘ ι) ((fderiv ℝ φ (ι x)).comp (fderiv ℝ ι x)) x :=
    hφ.hasFDerivAt.comp x hι.hasFDerivAt
  have h1 : pd3 a (fun y => φ (ι y)) x
      = fderiv ℝ φ (ι x) (fderiv ℝ ι x (dir3 a)) := by
    rw [hfun]
    simp only [pd3, hderiv.fderiv, ContinuousLinearMap.comp_apply]
  have hlin : ∀ v : Coords, fderiv ℝ φ (ι x) v = ∑ A : Fin 4, v A * pd A φ (ι x) := by
    intro v
    show (fderiv ℝ φ (ι x)).toLinearMap v
      = ∑ A : Fin 4, v A * (fderiv ℝ φ (ι x)).toLinearMap (dir A)
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [smul_eq_mul]
    rw [hsingle A]
  rw [h1, hlin]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show (fderiv ℝ ι x (dir3 a)) A = jac34 ι x A a from by
    simp [jac34, pd3, fderiv_apply hι A]]
  ring

/-- The chart derivative along the slice of the ambient Christoffel symbol composed with the
embedding is the ambient gradient of that symbol contracted with the Jacobian of the embedding. -/
theorem _root_.solution (g : MetricField) (ι : Coords3 → Coords) (x : Coords3)
    (a : Fin 3) (A B E : Fin 4) (hι : DifferentiableAt ℝ ι x)
    (hΓ : DifferentiableAt ℝ (christoffel g A B E) (ι x)) :
    pd3 a (fun y => christoffel g A B E (ι y)) x
      = ∑ F : Fin 4, pd F (christoffel g A B E) (ι x) * jac34 ι x F a :=
  pd3_comp_aux a (christoffel g A B E) ι x hΓ hι

end WeakCosmicCensorship
