-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Pub.CxChart.cxSheetSimpleNull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:16:54.809969+00:00
-- url     : https://prove2.me/submissions/99840cd0-b10a-4a01-8734-d9ad8b203286

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_e7.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheetB
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_34.hex_e9.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ConeChart
import Definitions.hex_da.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgDim
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_1a.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartZeroSet
import Definitions.hex_e9.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreChartDim
import Definitions.hex_aa.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGoodChartZeroSet
import Definitions.hex_4b.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGoodChartDim
import Definitions.hex_48.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PGoodChartModel
import Definitions.hex_a9.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PConeVanishingHomog
import Definitions.hex_4b.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PConeSliceIdeal
import Definitions.hex_68.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartDehomogPrime
import Definitions.hex_38.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PComponentsGenericCount
import Definitions.hex_f8.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSheetLift
import Definitions.hex_44.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsGenericCount
import Definitions.hex_00.hex_5c.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsSheetSimpleNull
import Definitions.hex_1a.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimpleOfCount
import Definitions.hex_40.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSheetSimpleNull
import Theorems.hex_60.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_cxGenericCount
import Theorems.hex_5f.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxChart_cxSimple_of_count


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxChart
open MvPolynomial GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ComplexSets
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver segre scaleBlock)
open ReciprocityTheory.AnForm.R (conePts)
open MeasureTheory CxInt CxComp
namespace GlobalTheory.CompanionTheory.Ar.Pub.CxChart
theorem _root_.solution : ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
    (Q : Ideal (MRingOver ℂ ι)) (e : ℕ) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)),
    IsCxVar Q e → IsSetGoodProj (conePts Q) Ψ →
    volume {y : Fin e → ℂ | ∃ w ∈ setFibre (conePts Q) Ψ y, (∃ γ, IsSetSheet (conePts Q) Ψ y w γ) ∧
      ¬ cxSimple (conePts Q) Ψ w} = 0 := by
  intro K _ ι _ Q e Ψ hQ hΨ
  obtain ⟨d, hbd, hnull⟩ := cxGenericCount hQ Ψ hΨ
  refine measure_mono_null (fun y hy => ?_) hnull
  obtain ⟨w, hw, -, hns⟩ := hy
  exact fun hgood => hns (cxSimple_of_count hbd hgood.1 hgood.2 hw)
end GlobalTheory.CompanionTheory.Ar.Pub.CxChart
