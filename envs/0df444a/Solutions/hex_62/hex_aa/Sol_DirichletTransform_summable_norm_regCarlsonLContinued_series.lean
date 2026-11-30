-- Prove2me | solution 1 for DirichletTransform.summable_norm_regCarlsonLContinued_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:41:09.198132+00:00
-- url     : https://prove2.me/submissions/1b5c7427-45c8-4ea8-b3e4-5405516fc4ae

module
public import Definitions.hex_b7.hex_38.Def_Carlson_L_Continuation
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_a0.hex_2e.Def_Carlson_RPolynomial_TaylorContinuation
public import Definitions.hex_10.hex_89.Def_Carlson_L_Series
public import Theorems.hex_0d.hex_aa.Thm_DirichletTransform_ball_one_subset_slitPlane
public import Theorems.hex_f8.hex_36.Thm_DirichletTransform_analyticOnNhd_carlsonLKernel
public import Theorems.hex_a0.hex_de.Thm_DirichletTransform_summable_norm_regCarlsonTaylorSeries


set_option autoImplicit true
@[expose] public section
open Complex Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz1 : ‖fun i => z i - 1‖ < 1) :
    Summable (fun n => ‖carlsonLCoeff n t * regCarlsonR n (fun i => z i - 1) b‖) :=
  summable_norm_regCarlsonTaylorSeries
    ((analyticOnNhd_carlsonLKernel t).mono ball_one_subset_slitPlane) hz1 b
end DirichletTransform
