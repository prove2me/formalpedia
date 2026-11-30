-- Prove2me | solution 1 for DirichletTransform.analyticOnNhd_regCarlsonSSeries
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:38:33.101287+00:00
-- url     : https://prove2.me/submissions/bd862653-f96c-4714-bf9f-96e57ae0d463

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Theorems.hex_36.hex_15.Thm_DirichletTransform_regCarlsonSSeries_eq_tsum_regCarlsonR
public import Theorems.hex_fa.hex_41.Thm_DirichletTransform_analyticOnNhd_regCarlsonR
public import Theorems.hex_2f.hex_95.Thm_DirichletTransform_exists_summable_norm_regCarlsonR_div_factorial_on_compact_parameters
public import Theorems.hex_42.hex_0d.Thm_analyticOnNhd_tsum_of_summable_norm_on_compacts


set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z : ι → ℂ) :
    AnalyticOnNhd ℂ (regCarlsonSSeries z) Set.univ := by
  rw [show regCarlsonSSeries z = fun b ↦ ∑' n : ℕ,
      (Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b by
    funext b
    exact regCarlsonSSeries_eq_tsum_regCarlsonR z b]
  apply analyticOnNhd_tsum_of_summable_norm_on_compacts isOpen_univ
  · intro n
    exact analyticOnNhd_const.mul (analyticOnNhd_regCarlsonR n z)
  · intro K hKuniv hK
    exact exists_summable_norm_regCarlsonR_div_factorial_on_compact_parameters z hK
end DirichletTransform
