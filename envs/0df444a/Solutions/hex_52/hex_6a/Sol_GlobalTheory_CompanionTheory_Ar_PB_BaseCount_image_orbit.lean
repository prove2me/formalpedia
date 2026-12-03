-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.BaseCount.image_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T23:02:52.452515+00:00
-- url     : https://prove2.me/submissions/e0081109-b523-435e-840e-aec28075188d

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5c.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogProdInt
import Definitions.hex_1c.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ExistsNormalise
import Definitions.hex_21.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AevalNeZeroOfNotMem
import Definitions.hex_0b.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_POrbitCompNonvanish
import Definitions.hex_10.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Imports
import Definitions.hex_8e.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartNormPts
import Definitions.hex_01.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartSpecCount
import Definitions.hex_a5.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartPrimElt
import Definitions.hex_04.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocAwaySpec
import Definitions.hex_33.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PChartScalingIndep
import Definitions.hex_f8.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PAdjoinIndepRelfinrank
import Definitions.hex_c9.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGenFibreChartDeg
import Definitions.hex_55.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCoordRatioDeg
import Definitions.hex_09.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ChangeOfModel
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_3b.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsArithVarOfBlockAlgebraic
import Definitions.hex_e1.hex_28.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MCoordIdealCompLeImageZ
import Definitions.hex_8e.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticFourth
import Theorems.hex_4c.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseCount_sameOrbit_comp_inlV
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseCount
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {K' : Type} [Fintype K']
  {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.PB.BaseCount
theorem _root_.solution (z : (Σ k, Sum.elim ι' SingletonBlock k) → ℂ) :
    (fun w => w ∘ inlV (ι := ι') (ι₂ := SingletonBlock)) '' {w | SameOrbit w z} =
      {w | SameOrbit w (z ∘ inlV (ι := ι') (ι₂ := SingletonBlock))} := by
  ext w
  constructor
  · rintro ⟨w', hw', rfl⟩
    exact sameOrbit_comp_inlV hw'
  · rintro ⟨c, hc, rfl⟩
    refine ⟨fun p => Sum.elim c (fun _ => 1) p.1 * z p, ⟨Sum.elim c (fun _ => 1), ?_, rfl⟩, rfl⟩
    rintro (k | u)
    · exact hc k
    · exact one_ne_zero
end GlobalTheory.CompanionTheory.Ar.PB.BaseCount
