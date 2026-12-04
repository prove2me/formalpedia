-- Prove2me | solution 1 for GlobalTheory.FrameUnif.NormUnHol.normConst_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:35:23.262583+00:00
-- url     : https://prove2.me/submissions/75c09bcb-92f5-40dc-8ddd-c282bc7ea3c4

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_14.hex_fb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RdOrbIntOfLatZ
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_e1.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedModuliAlgebraicLawsChartWeightIntegralityStatement
import Definitions.hex_75.hex_55.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsThetaPtStatement
import Definitions.hex_00.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThetaPointsFrameRatioStatement
import Definitions.hex_71.hex_31.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsChartHolomorphicCoordinatesNearFrameStatement
import Definitions.hex_8c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnExponentialFrameMatrixStatement
import Definitions.hex_06.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnThetaAlgebraicGeneratorFactorStatement
import Definitions.hex_2b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnNaturalRuleHolomorphicFramesStatement
import Definitions.hex_44.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifferentiableOnReadingsNormalisedThetaPoints

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.FrameUnif GlobalTheory.FrameUnif.NormUnHol
namespace GlobalTheory.FrameUnif.NormUnHol
theorem _root_.solution {E : Type} [Field E] {g : ℕ} (ty : Fin g → (E →+* ℂ)) {ξ : E} (hξ : ξ ≠ 0) :
    Real.sqrt (2 ^ g / ∏ j, (2 * ‖ty j ξ‖)) ≠ 0 := by
  have hpos : ∀ j, 0 < 2 * ‖ty j ξ‖ := fun j => by
    have : ty j ξ ≠ 0 := (map_ne_zero (ty j)).mpr hξ
    positivity
  exact (Real.sqrt_pos.mpr (div_pos (by positivity) (Finset.prod_pos fun j _ => hpos j))).ne'
end GlobalTheory.FrameUnif.NormUnHol
