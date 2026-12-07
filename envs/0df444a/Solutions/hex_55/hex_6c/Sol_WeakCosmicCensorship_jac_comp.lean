-- Prove2me | solution 1 for WeakCosmicCensorship.jac_comp
-- status  : ACCEPTED   (prove)
-- author  : @BishopWolf
-- created : 2026-12-07T00:19:00.917825+00:00
-- url     : https://prove2.me/submissions/e4f5f3c5-fe3b-49bc-9ea2-ed32f61cf22a

import Mathlib
import Definitions.hex_67.hex_01.Def_scc_coordinate_framework

open Set StrongCosmicCensorship

/-- The four-dimensional chain rule for the chart derivative, used below for the coordinates of
`F`.  It is a private copy because the platform preamble carries only the `Definitions` modules. -/
private lemma pd_chain (a : Fin 4) (φ : Coords → ℝ) (F : Coords → Coords) (x : Coords)
    (hφ : DifferentiableAt ℝ φ (F x)) (hF : DifferentiableAt ℝ F x) :
    pd a (fun y => φ (F y)) x = ∑ A : Fin 4, pd A φ (F x) * jac F x A a := by
  have hsingle : ∀ A : Fin 4, (fun j : Fin 4 => if A = j then 1 else 0) = dir A := by
    intro A
    funext j
    by_cases hj : j = A
    · subst hj; simp [dir]
    · simp [dir, Ne.symm hj]
  have hfun : (fun y => φ (F y)) = φ ∘ F := rfl
  have hderiv : HasFDerivAt (φ ∘ F) ((fderiv ℝ φ (F x)).comp (fderiv ℝ F x)) x :=
    hφ.hasFDerivAt.comp x hF.hasFDerivAt
  have h1 : pd a (fun y => φ (F y)) x
      = fderiv ℝ φ (F x) (fderiv ℝ F x (dir a)) := by
    rw [hfun]
    simp only [pd, hderiv.fderiv, ContinuousLinearMap.comp_apply]
  have hlin : ∀ v : Coords, fderiv ℝ φ (F x) v = ∑ A : Fin 4, v A * pd A φ (F x) := by
    intro v
    show (fderiv ℝ φ (F x)).toLinearMap v
      = ∑ A : Fin 4, v A * (fderiv ℝ φ (F x)).toLinearMap (dir A)
    rw [LinearMap.pi_apply_eq_sum_univ]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [smul_eq_mul]
    rw [hsingle A]
  rw [h1, hlin]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [show (fderiv ℝ F x (dir a)) A = jac F x A a from by
    simp [jac, pd, fderiv_apply hF A]]
  ring

/-- The Jacobian of a composition is the product of the Jacobians. -/
theorem solution (F G : Coords → Coords) (x : Coords)
    (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x) :
    jac (F ∘ G) x = jac F (G x) * jac G x := by
  ext a b
  simp only [jac, Matrix.of_apply, Matrix.mul_apply, Function.comp_apply]
  have hFcoord : DifferentiableAt ℝ (fun y => F y a) (G x) :=
    (differentiableAt_apply (𝕜 := ℝ) (i := a) (f := F (G x))).comp (G x) hF
  rw [pd_chain b (fun y => F y a) G x hFcoord hG]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [jac]
