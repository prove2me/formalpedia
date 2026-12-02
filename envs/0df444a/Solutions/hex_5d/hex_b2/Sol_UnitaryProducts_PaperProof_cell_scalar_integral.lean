-- Prove2me | solution 1 for UnitaryProducts.PaperProof.cell_scalar_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:57:48.414069+00:00
-- url     : https://prove2.me/submissions/6ae6c8fb-e6f9-47d9-adf9-ea8bd19a1712

module
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_50.hex_14.Def_UnitaryProducts_PaperProof_IntegralCell
public import Theorems.hex_23.hex_d3.Thm_UnitaryProducts_Paper_hasDerivAt_ofReal
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Dressed
open UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
namespace UnitaryProducts.PaperProof
theorem _root_.solution {x : ℝ} (hx : x ≠ 0) (τ : ℝ) :
    (∫ s in (0 : ℝ)..τ, (s : ℂ) * Complex.exp (I * s * x)) =
      (Complex.exp (I * τ * x) * (1 - I * τ * x) - 1) / (x : ℂ)^2 := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  let P : ℝ → ℂ := fun t ↦ Complex.exp (I * t * x) * (1 - I * t * x) / (x : ℂ)^2
  have hd (t : ℝ) : HasDerivAt P ((t : ℂ) * Complex.exp (I * t * x)) t := by
    have ht := ((hasDerivAt_ofReal t).const_mul I).mul_const (x : ℂ)
    refine (((ht.cexp.mul (ht.const_sub 1)).div_const ((x : ℂ)^2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    field_simp
    ring_nf
    simp only [I_sq]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous fun t : ℝ ↦
      (t : ℂ) * Complex.exp (I * t * x)).intervalIntegrable _ _)]
  simp only [P, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, sub_zero, one_mul]
  ring
end UnitaryProducts.PaperProof
