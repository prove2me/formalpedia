-- Prove2me | solution 1 for UnitaryProducts.PaperProof.NonnegativeSeries.analytic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:29:05.120068+00:00
-- url     : https://prove2.me/submissions/8529761c-08ba-4642-96ba-ec706d2f1cf8

module
public import Definitions.hex_2b.hex_0d.Def_UnitaryProducts_PaperProof_UnifiedDerivative
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Theorems.hex_e7.hex_ae.Thm_UnitaryProducts_Corrector_analyticOnNhd_tsum_coeff
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
namespace UnitaryProducts.PaperProof
namespace NonnegativeSeries
theorem _root_.solution {c : ℕ → ℝ} (hc : NonnegativeSeries c) :
    AnalyticOnNhd ℂ (algebraSeries c : A → A) (Metric.ball 0 (2 * π)) := by
  apply analyticOnNhd_tsum_coeff (by positivity)
  intro r hr0 hr
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc.nonneg _)] using
    hc.converges r hr0 hr
end NonnegativeSeries
end UnitaryProducts.PaperProof
