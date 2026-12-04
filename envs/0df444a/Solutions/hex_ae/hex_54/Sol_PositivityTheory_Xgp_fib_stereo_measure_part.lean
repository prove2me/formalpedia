-- Prove2me | solution 1 for PositivityTheory.Xgp.fib_stereo.measure_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:39:04.275461+00:00
-- url     : https://prove2.me/submissions/ed8a43ab-4b3b-48db-8129-21614a6f9e2d

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_ba.hex_e0.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LintegralStereo
import Definitions.hex_5e.hex_f5.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XFibStereo
import Theorems.hex_c5.hex_f8.Thm_PositivityTheory_Xgp_fib_stereo_map_stereo
import Theorems.hex_0f.hex_0b.Thm_PositivityTheory_Xgp_fib_stereo_measurable_nE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_stereo
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PositivityTheory.Xgp.fib_stereo
theorem _root_.solution (f : (Fin 3 → ℝ) → ℝ) (hf : Measurable f) :
    (Integrable (fun a : ℂ => f (nF a) * (Real.pi⁻¹ / (1 + ‖a‖ ^ 2) ^ 2)) ↔
      Integrable (fun m : ReciprocityTheory.ChartRestriction.G.AI.S2 => f fun i => (m : ReciprocityTheory.ChartRestriction.G.AI.E3) i)
        ReciprocityTheory.ChartRestriction.G.AI.sphereMeasure) ∧
    ∫ a : ℂ, f (nF a) * (Real.pi⁻¹ / (1 + ‖a‖ ^ 2) ^ 2) =
      ∫ m : ReciprocityTheory.ChartRestriction.G.AI.S2, f (fun i => (m : ReciprocityTheory.ChartRestriction.G.AI.E3) i)
        ∂ ReciprocityTheory.ChartRestriction.G.AI.sphereMeasure := by
  set gE : GroundTheory.Heights₂.Heights.FlagBundles.E3 → ℝ := fun x => f (fun i => x i) with hgE
  have hgm : Measurable gE :=
    hf.comp (PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin 3 => ℝ)).measurable
  set w : ℂ → ℝ≥0 := fun a => Real.toNNReal (wt a) with hw
  have hwm : Measurable w := Measurable.real_toNNReal (by unfold wt; fun_prop)
  have hmap : (volume.withDensity fun a : ℂ => (w a : ℝ≥0∞)).map nE =
      GroundTheory.Heights₂.Heights.FlagBundles.sphereMeasure.map
        (fun m : GroundTheory.Heights₂.Heights.FlagBundles.Sphere2 => (m : GroundTheory.Heights₂.Heights.FlagBundles.E3)) :=
    map_stereo
  have hpt : (fun a : ℂ => f (nF a) * (Real.pi⁻¹ / (1 + ‖a‖ ^ 2) ^ 2)) =
      fun a => w a • gE (nE a) := by
    funext a
    have hnn : 0 ≤ wt a := by unfold wt; positivity
    rw [NNReal.smul_def, smul_eq_mul, hw, Real.coe_toNNReal _ hnn]
    show f (nF a) * _ = wt a * f (nF a)
    unfold wt
    ring
  have hnE := measurable_nE.aemeasurable (μ := volume.withDensity fun a : ℂ => (w a : ℝ≥0∞))
  have hco : AEMeasurable (fun m : GroundTheory.Heights₂.Heights.FlagBundles.Sphere2 =>
      (m : GroundTheory.Heights₂.Heights.FlagBundles.E3)) GroundTheory.Heights₂.Heights.FlagBundles.sphereMeasure :=
    measurable_subtype_coe.aemeasurable
  constructor
  · rw [hpt, ← integrable_withDensity_iff_integrable_smul₀ hwm.aemeasurable]
    refine (integrable_map_measure (g := gE) hgm.aestronglyMeasurable hnE).symm.trans ?_
    rw [hmap]
    exact integrable_map_measure hgm.aestronglyMeasurable hco
  · rw [hpt, ← integral_withDensity_eq_integral_smul hwm]
    refine (integral_map hnE hgm.aestronglyMeasurable).symm.trans ?_
    rw [hmap]
    exact integral_map hco hgm.aestronglyMeasurable
end PositivityTheory.Xgp.fib_stereo
