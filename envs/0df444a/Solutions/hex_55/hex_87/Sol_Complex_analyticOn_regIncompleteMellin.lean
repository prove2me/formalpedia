-- Prove2me | solution 1 for Complex.analyticOn_regIncompleteMellin
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:14:41.229102+00:00
-- url     : https://prove2.me/submissions/0bb41d6f-4674-4de4-a6ac-54bc873a4c30

module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.AffineSpace.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Definitions.hex_39.hex_d6.Def_Pochhammer_Gamma
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Theorems.hex_5f.hex_4c.Thm_Complex_integral_Icc_eq_mellin_indicator
public import Theorems.hex_c3.hex_f7.Thm_Complex_locallyIntegrableOn_indicator_Ioc
public import Theorems.hex_51.hex_04.Thm_Complex_isBigO_atTop_indicator_Ioc
public import Theorems.hex_84.hex_ca.Thm_Complex_isBigO_nhdsGT_zero_indicator_Ioc

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Set Filter intervalIntegral
open scoped Topology
public section
noncomputable section
open Complex
namespace Complex
theorem _root_.solution {a : ℝ} (_ha : 0 < a) {K : ℝ → ℂ}
    (hK : ContinuousOn K (Icc 0 a)) :
    AnalyticOn ℂ (fun α => regIncompleteMellin α a K) {α : ℂ | 0 < α.re} := by
  have hopen : IsOpen {α : ℂ | 0 < α.re} := isOpen_lt continuous_const Complex.continuous_re
  let Kext := Set.indicator (Ioc (0 : ℝ) a) K
  have hloc := locallyIntegrableOn_indicator_Ioc hK
  have hf_bot := isBigO_nhdsGT_zero_indicator_Ioc hK
  have hEq : EqOn (fun α => regIncompleteMellin α a K)
      (fun α => (Gamma α)⁻¹ * mellin Kext α) {α | 0 < α.re} := by
    intro α _
    dsimp [regIncompleteMellin]
    rw [integral_Icc_eq_mellin_indicator (α := α) (a := a) (K := K)]
  refine DifferentiableOn.analyticOn ?_ hopen
  intro α hα
  have hf_top := isBigO_atTop_indicator_Ioc (a := a) K (α.re + 1)
  have hM : DifferentiableAt ℂ (mellin Kext) α :=
    mellin_differentiableAt_of_isBigO_rpow hloc hf_top (lt_add_one _) hf_bot hα
  have hprod : DifferentiableAt ℂ (fun β => (Gamma β)⁻¹ * mellin Kext β) α :=
    (differentiable_one_div_Gamma α).mul hM
  have hev : (fun β => regIncompleteMellin β a K) =ᶠ[𝓝 α]
      fun β => (Gamma β)⁻¹ * mellin Kext β := by
    filter_upwards [hopen.mem_nhds hα] with β hβ
    exact hEq hβ
  exact (hprod.congr_of_eventuallyEq hev).differentiableWithinAt
end Complex
