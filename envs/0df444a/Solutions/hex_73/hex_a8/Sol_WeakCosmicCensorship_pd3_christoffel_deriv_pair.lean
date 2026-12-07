-- Prove2me | solution 1 for WeakCosmicCensorship.pd3_christoffel_deriv_pair
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-06T11:15:21.69463+00:00
-- url     : https://prove2.me/submissions/f1cf9f0a-badf-48b0-b14a-721f1237bc63

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework
import Definitions.hex_5f.hex_f3.Def_wcc_initial_data
import Definitions.hex_60.hex_18.Def_wcc_spacetime

open Set StrongCosmicCensorship

namespace WeakCosmicCensorship

/-- The chain rule for a function of the ambient point composed with the embedding. -/
private lemma pd3_comp_aux (a : Fin 3) (φ : Coords → ℝ) (ι : Coords3 → Coords) (x : Coords3)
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

/-- The chain rule for the ambient Christoffel symbol composed with the embedding. -/
private lemma pd3_christoffel_comp_aux (g : MetricField) (ι : Coords3 → Coords) (x : Coords3)
    (a : Fin 3) (A B E : Fin 4)
    (hι : DifferentiableAt ℝ ι x)
    (hΓ : DifferentiableAt ℝ (christoffel g A B E) (ι x)) :
    pd3 a (fun y => christoffel g A B E (ι y)) x
      = ∑ F : Fin 4, pd F (christoffel g A B E) (ι x) * jac34 ι x F a :=
  pd3_comp_aux a (christoffel g A B E) ι x hΓ hι

/-- The derivative half of the ambient Riemann tensor pulled back to the slice. -/
theorem _root_.solution (g : MetricField) (ι : Coords3 → Coords) (x : Coords3)
    (c d : Fin 3) (A B C D : Fin 4)
    (hι : DifferentiableAt ℝ ι x)
    (hΓC : DifferentiableAt ℝ (christoffel g A B C) (ι x))
    (hΓD : DifferentiableAt ℝ (christoffel g A B D) (ι x)) :
    pd3 c (fun y => christoffel g A B D (ι y)) x
        - pd3 d (fun y => christoffel g A B C (ι y)) x
      = (∑ F : Fin 4, pd F (christoffel g A B D) (ι x) * jac34 ι x F c)
        - ∑ F : Fin 4, pd F (christoffel g A B C) (ι x) * jac34 ι x F d := by
  rw [pd3_christoffel_comp_aux (g := g) (ι := ι) (x := x) (a := c) (A := A) (B := B) (E := D)
        hι hΓD,
      pd3_christoffel_comp_aux (g := g) (ι := ι) (x := x) (a := d) (A := A) (B := B) (E := C)
        hι hΓC]

end WeakCosmicCensorship
