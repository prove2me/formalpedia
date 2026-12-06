-- Prove2me | solution 1 for GlobalTheory.LocalData.Towers.exists_tower
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:00:06.597944+00:00
-- url     : https://prove2.me/submissions/a224e308-f6e5-4c15-82ee-c06807005bf3

import Mathlib
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_da.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepLaws
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a0.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLocalModelSystemAmpleFramesFullLevelStatement
import Definitions.hex_64.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HomExtensionSemiAbelianDiscreteValuationRingStatement
import Definitions.hex_75.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFullLevelAmpleModelOfSemistableReductionStatement
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SemistableReductionPpavPadicFieldStatement
import Definitions.hex_82.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModuliSchemeLevelMapsHeckePointsStatement
import Definitions.hex_b1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHoldStatement
import Definitions.hex_7e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsTransitionMapRaisedModelsStatement
import Definitions.hex_d6.hex_29.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SemiAbelianHomExtendsUniquelyOverDvrStatement
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TypeFnPeriodExistModuliNonemptyStatement
import Definitions.hex_2c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModuliConsequenceOfAbelianSchemeLawsStatement
import Definitions.hex_2d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionField
import Definitions.hex_39.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrimeToPartLevelExistsUniqueMono
import Definitions.hex_cf.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsValuationSubringComapEqNonunits
import Definitions.hex_9b.hex_69.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_ExistsGoodLevel
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTower
import Theorems.hex_da.hex_aa.Thm_GlobalTheory_LocalData_Towers_exists_towerAt
import Theorems.hex_a4.hex_df.Thm_GlobalTheory_LocalData_Towers_nonempty_tower
import Theorems.hex_82.hex_3d.Thm_GlobalTheory_T_all_uniformization_laws_hold
import Theorems.hex_7c.hex_a1.Thm_GlobalTheory_T_exists_fullLevelAmpleModel_of_semistableReduction
import Theorems.hex_33.hex_64.Thm_GlobalTheory_T_exists_localModelSystem_ampleFrames_fullLevel
import Theorems.hex_e9.hex_1d.Thm_GlobalTheory_T_homExtension_semiAbelian_discreteValuationRing
import Theorems.hex_54.hex_80.Thm_GlobalTheory_T_semistableReduction_ppav_padicField
import Theorems.hex_2c.hex_d4.Thm_P2M_GlobalTheory_T_moduliScheme_levelMaps_heckePoints__666545b31d36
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
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain IsLocalRing ReciprocityTheory.ChartRestriction.G.Geo.Tor
  Formalism.L2.Pj GlobalTheory.Models
open GlobalTheory GlobalTheory.LocalData GlobalTheory.LocalData.Towers
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {D : Datum H}
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), 1 ≤ Dw.p + Dw.q → (∀ p : ℕ, p.Prime → l.GoodAt p) → ∀ p : ℕ, ∃ Tw : PointsOfFlagModel.Tower p Xo c, p.Prime → PointsOfFlagModel.TowerAt Tw := by
  intro E _ _ _ H D l Xo c hD hg p
  classical
  obtain ⟨Xf, rfl⟩ : ∃ Xf : ∀ l : Level H, Moduli D l, Xf l = Xo :=
    ⟨Function.update (fun l => (GlobalTheory.T.moduliScheme_levelMaps_heckePoints'.1 E H D l hD).some) l Xo, Function.update_self ..⟩
  obtain ⟨L1, L2, L3, -⟩ := GlobalTheory.T.all_uniformization_laws_hold
  obtain ⟨S, -⟩ := GlobalTheory.T.exists_localModelSystem_ampleFrames_fullLevel GlobalTheory.T.homExtension_semiAbelian_discreteValuationRing L1 L2 L3 (GlobalTheory.T.exists_fullLevelAmpleModel_of_semistableReduction GlobalTheory.T.semistableReduction_ppav_padicField) E H D Xf hD (GlobalTheory.T.moduliScheme_levelMaps_heckePoints'.2 E H D hD).1
  by_cases hp : p.Prime
  · obtain ⟨Tw, h⟩ := exists_towerAt S hD l c hp (hg p hp)
    exact ⟨Tw, fun _ => h⟩
  · obtain ⟨Tw⟩ := nonempty_tower S l c hg p
    exact ⟨Tw, fun h => absurd h hp⟩
