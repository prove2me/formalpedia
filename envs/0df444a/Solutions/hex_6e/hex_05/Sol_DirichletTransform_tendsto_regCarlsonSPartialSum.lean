-- Prove2me | solution 1 for DirichletTransform.tendsto_regCarlsonSPartialSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:30:25.165615+00:00
-- url     : https://prove2.me/submissions/13b39fc7-5de9-4e0a-8eab-cbd51caa1cee

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Theorems.hex_36.hex_15.Thm_DirichletTransform_regCarlsonSSeries_eq_tsum_regCarlsonR

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]
namespace DirichletTransform
theorem _root_.solution (z b : ι → ℂ)
    (h : Summable fun n : ℕ ↦ (Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b) :
    Filter.Tendsto (fun N ↦ regCarlsonSPartialSum N z b) Filter.atTop
      (nhds (regCarlsonSSeries z b)) := by
  rw [regCarlsonSSeries_eq_tsum_regCarlsonR]
  exact h.hasSum.tendsto_sum_nat
end DirichletTransform
