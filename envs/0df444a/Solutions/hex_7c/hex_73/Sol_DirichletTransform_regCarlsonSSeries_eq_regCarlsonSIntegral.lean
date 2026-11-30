-- Prove2me | solution 1 for DirichletTransform.regCarlsonSSeries_eq_regCarlsonSIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:58:05.962436+00:00
-- url     : https://prove2.me/submissions/2a26545f-dd11-428d-9929-cd74a1585391

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Theorems.hex_36.hex_15.Thm_DirichletTransform_regCarlsonSSeries_eq_tsum_regCarlsonR
public import Theorems.hex_93.hex_72.Thm_DirichletTransform_hasSum_regCarlsonR_div_factorial_eq_regCarlsonSIntegral

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution
    (z : ι → ℂ) {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    regCarlsonSSeries z b = regCarlsonSIntegral b z := by
  rw [regCarlsonSSeries_eq_tsum_regCarlsonR]
  exact (hasSum_regCarlsonR_div_factorial_eq_regCarlsonSIntegral z hb).tsum_eq
end DirichletTransform
