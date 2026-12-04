-- Prove2me | solution 1 for GlobalTheory.ArcType.fderiv_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:44:34.0832+00:00
-- url     : https://prove2.me/submissions/9244d4c4-b2e6-478b-b553-fc5dad6157d0

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_24.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantLieBasisArcGroup
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_eb.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangentStatement
import Definitions.hex_22.hex_db.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_RelabelEmbeddingsGoodBijectiveConjCompat
import Definitions.hex_2a.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcLetterAnalyticVectorsIndependentBlockType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcType
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries MonObj
namespace GlobalTheory.ArcType
theorem _root_.solution {g : ℕ} (a : Fin g → ℂ) (ha : ∀ k, a k ≠ 0) (F : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    fderiv ℂ (fun z => F (fun k => a k * z k)) 0 z = fderiv ℂ F 0 (fun k => a k * z k) := by
  let L : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ) :=
    (LinearEquiv.piCongrRight fun k => LinearEquiv.smulOfNeZero ℂ ℂ (a k) (ha k)).toContinuousLinearEquiv
  have := L.comp_right_fderiv (f := F) (x := 0)
  rw [map_zero] at this
  exact congrArg (fun D => D z) this
end GlobalTheory.ArcType
