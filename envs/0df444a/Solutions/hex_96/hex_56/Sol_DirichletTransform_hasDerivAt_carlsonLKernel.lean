-- Prove2me | solution 1 for DirichletTransform.hasDerivAt_carlsonLKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:12:35.871758+00:00
-- url     : https://prove2.me/submissions/59d7b296-f3fe-44fa-8d40-b8c4a89af719

module
public import Definitions.hex_96.hex_92.Def_Carlson_L_Basic
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt (carlsonLKernel t)
      (t * carlsonLKernel (t - 1) w + w ^ (t - 1)) w := by
  have h := (Complex.hasStrictDerivAt_cpow_const hw (c := t)).hasDerivAt.mul
    (Complex.hasDerivAt_log hw)
  have hp : w ^ t * w⁻¹ = w ^ (t - 1) := by
    rw [cpow_sub _ _ (slitPlane_ne_zero hw), cpow_one, div_eq_mul_inv]
  apply h.congr_deriv
  change t * w ^ (t - 1) * log w + w ^ t * w⁻¹ =
    t * (w ^ (t - 1) * log w) + w ^ (t - 1)
  rw [hp]
  ring
end DirichletTransform
