-- Prove2me | solution 1 for GlobalTheory.Unf.Contr.exchange_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T10:18:23.557483+00:00
-- url     : https://prove2.me/submissions/3d48f50d-3926-4140-bb48-4272e50c7fd8

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_f8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumProductCompatibilityStatement
import Definitions.hex_f5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselFourierJacobiContractedIsThetaFunEachVariaStatement
import Definitions.hex_bb.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumThetaJointlyContinuousStatement
import Definitions.hex_13.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepresentationRationalTranslateSubstitutionStatement
import Definitions.hex_95.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMovPair
import Definitions.hex_b2.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicUnitaryTopology
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_8b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepEqTwoThetaColumnLifts
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.Contr
variable {D : D7}
namespace GlobalTheory.Unf.Contr
theorem _root_.solution {α β : Type} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [OpensMeasurableSpace β] [SecondCountableTopologyEither α β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (X₂ : α → ℂ) (φ : β → ℂ) (X₁ : β → α → ℂ)
    (hc : Continuous fun p : α × β => X₂ p.1 * (φ p.2 * X₁ p.2 p.1)) (C : ℝ)
    (hb : ∀ w h, ‖X₂ w * (φ h * X₁ h w)‖ ≤ C) :
    ∫ w, X₂ w * ∫ h, φ h * X₁ h w ∂ν ∂μ = ∫ h, φ h * ∫ w, X₂ w * X₁ h w ∂μ ∂ν := by
  have hint : Integrable (Function.uncurry fun w h => X₂ w * (φ h * X₁ h w)) (μ.prod ν) :=
    (integrable_const C).mono' hc.aestronglyMeasurable (ae_of_all _ fun p => hb p.1 p.2)
  calc ∫ w, X₂ w * ∫ h, φ h * X₁ h w ∂ν ∂μ = ∫ w, ∫ h, X₂ w * (φ h * X₁ h w) ∂ν ∂μ := by
        congr 1; funext w; rw [integral_const_mul]
    _ = ∫ h, ∫ w, X₂ w * (φ h * X₁ h w) ∂μ ∂ν := integral_integral_swap hint
    _ = ∫ h, φ h * ∫ w, X₂ w * X₁ h w ∂μ ∂ν := by
        congr 1; funext h; rw [← integral_const_mul]; congr 1; funext w; ring
end GlobalTheory.Unf.Contr
