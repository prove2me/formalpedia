-- Prove2me | solution 1 for GlobalTheory.Dict.theta_sum_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:34:24.602078+00:00
-- url     : https://prove2.me/submissions/050444ab-99ee-434a-b004-c23317af470b

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
import Definitions.hex_02.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PolyDerivMonomialOne
import Definitions.hex_81.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsVacuaAndMultipliers
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_38.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StableFormsEqSumThetaSeriesFreeLowerRowsStatement
import Definitions.hex_59.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLetterRowWeightDictionaryStatement
import Definitions.hex_7e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HarmonicRowHighestEqSpanIntegralHarmonicStatement
import Definitions.hex_ba.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FgOfSmulLe
import Definitions.hex_e2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UniformisationComponentLatticesMarkingsStatement
import Definitions.hex_d4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsClassicalLevelDataCoverSelfDualStatement
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsComponentsLatticesMovedToLevelFamilyStatement
import Definitions.hex_38.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsStabiliserInvariantPullBoundedSectionStatement
import Definitions.hex_fd.hex_46.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_VacuumMultiplierEqOneOnStabiliserStatement
import Definitions.hex_2d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ShortSeriesReadingsEqClassicalThetaSeriesStatement
import Definitions.hex_80.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CuspFormsVanishingOffFramesLeSpanShortTheta
import Theorems.hex_49.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_I2_jof_polyDeriv_sum
import Theorems.hex_5b.hex_6b.Thm_ReciprocityTheory_ChartRestriction_G_I2_polyDeriv_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict
namespace GlobalTheory.Dict
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
    (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (φ : TF n g)
    {m : ℕ} (t : Fin m → ℂ) (P : Fin m → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)) (x : Frame X.Ψ r) :
    thP X hr bas idx φ (∑ i, t i • P i) x = ∑ i, t i * thP X hr bas idx φ (P i) x := by
  unfold thP
  rw [I2.jof_polyDeriv_sum]
  exact Finset.sum_congr rfl fun i _ => I2.polyDeriv_smul _ _ _ _ _
end GlobalTheory.Dict
