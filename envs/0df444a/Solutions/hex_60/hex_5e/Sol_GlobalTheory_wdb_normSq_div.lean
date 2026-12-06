-- Prove2me | solution 1 for GlobalTheory.wdb_normSq_div
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:26:50.260303+00:00
-- url     : https://prove2.me/submissions/808c5c13-b7a7-482b-b067-60a9467b8eea

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_06.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfM
import Definitions.hex_94.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_DifferentiableChart
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_81.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFactorAndDensityNearOneInFlagChart
import Definitions.hex_0d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChartSubFormEntryLe
import Definitions.hex_29.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarDerivCutoffNormSqBoundAnnulus
import Theorems.hex_af.hex_4c.Thm_ReciprocityTheory_L2DbarEstimates_fderiv_ofReal_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal Matrix
open GlobalTheory
open Complex ComplexConjugate
theorem solution {n : ℕ} (ρ : ℝ) (j : Fin n) (z : V n) :
    wdb n j (fun w : V n => (((‖w‖ ^ 2 / ρ ^ 2 : ℝ)) : ℂ)) z = z j / (ρ ^ 2 : ℝ) := by
  have h1 := ((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_smul ((ρ ^ 2)⁻¹ : ℝ)
  have e : (fun w : V n => ‖w‖ ^ 2 / ρ ^ 2) = fun w => ((ρ ^ 2)⁻¹ : ℝ) • ‖w‖ ^ 2 := by
    funext w; simp [smul_eq_mul, div_eq_inv_mul]
  have hv : HasFDerivAt (fun w : V n => ‖w‖ ^ 2 / ρ ^ 2) (((ρ ^ 2)⁻¹ : ℝ) • (2 • innerSL ℝ z)) z := by
    rw [e]; exact h1
  unfold wdb
  rw [fderiv_ofReal_apply hv.differentiableAt, fderiv_ofReal_apply hv.differentiableAt, hv.fderiv]
  simp only [bas, ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul]
  have hr : ∀ x y : V n, inner ℝ x y = re (inner ℂ x y) := by
    intro x y
    rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  rw [hr, hr, inner_smul_right,
    EuclideanSpace.inner_single_right]
  rw [div_eq_mul_inv (z j), ← Complex.ofReal_inv]
  generalize (ρ ^ 2)⁻¹ = r
  apply Complex.ext <;> simp <;> ring
