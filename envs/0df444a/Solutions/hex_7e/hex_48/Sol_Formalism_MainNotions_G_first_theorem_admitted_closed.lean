-- Prove2me | solution 1 for Formalism.MainNotions.G.first_theorem_admitted_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:33:52.156285+00:00
-- url     : https://prove2.me/submissions/e3e734ef-a506-4d11-aa10-2cba51ecc276

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4a.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities
import Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
import Definitions.hex_18.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight
import Definitions.hex_ab.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_PolBridge
import Definitions.hex_35.hex_d3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_CMFieldLemmas
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_93.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ProofLW
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_dc.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSk
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
import Definitions.hex_49.hex_5e.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SplitLow
import Definitions.hex_a4.hex_eb.Def_Lemmata_GeneralBFactUpperBis_Imports
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Theorems.hex_0f.hex_ea.Thm_Formalism_MainNotions_G_tool_statements_hold
import Theorems.hex_9d.hex_7d.Thm_Formalism_MainNotions_G_thresholds_and
import Theorems.hex_13.hex_67.Thm_Formalism_MainNotions_G_extended_windows_theorem
import Theorems.hex_24.hex_a7.Thm_Formalism_MainNotions_G_first_theorem_tools_admitted
import Theorems.hex_39.hex_d9.Thm_Formalism_MainNotions_G_CountingStatementReduction_weight_condition_of_integral_form
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_54.hex_56.Thm_Formalism_MainNotions_G_Joints_alternative_extension_gives_bound
import Theorems.hex_8c.hex_41.Thm_Formalism_MainNotions_G_Joints_bad_share_bound_of_extension
import Theorems.hex_50.hex_54.Thm_Formalism_MainNotions_G_Joints_bad_share_of_extension_proposition
import Theorems.hex_13.hex_28.Thm_Formalism_MainNotions_G_Joints_extension_gives_ratio_bound
import Theorems.hex_fc.hex_af.Thm_Formalism_MainNotions_G_Joints_fourth_extension_gives_ratio_bound
import Theorems.hex_cb.hex_71.Thm_Formalism_MainNotions_G_Joints_kappa_share_bound_of_extension
import Theorems.hex_80.hex_b3.Thm_Formalism_MainNotions_G_Joints_residue_bound_of_extension
import Theorems.hex_bf.hex_22.Thm_Formalism_MainNotions_G_Joints_weight_condition_of_integral_form
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}
open Formalism.BasicNotions
namespace Formalism.MainNotions.G
theorem _root_.solution (h70 : ExtremalProjectorTools) (h : Loc8All) (D : D7) : flipOneThree.AdmBE D := by
  obtain ⟨⟨⟨_, hT12, _, _, _⟩, _, _, _, _⟩, _, _⟩ := tool_statements_hold h70 D
  have hT := thresholds_and (h.p13A D) (thresholds_and (h.thresholdClauseOne D) (h.thresholdClauseThree D))
  intro Cc hCc
  obtain ⟨A0, hA0, h15⟩ := extended_windows_theorem h70 h D Cc hCc
  obtain ⟨B0, _, hT⟩ := hT Cc hCc
  refine ⟨max A0 B0, lt_max_of_lt_left hA0, fun C₀ hC0 => ?_⟩
  obtain ⟨A1, hA1, h15⟩ := h15 C₀ (le_trans (le_max_left _ _) hC0)
  obtain ⟨B1, _, hT⟩ := hT C₀ (le_trans (le_max_right _ _) hC0)
  refine ⟨max A1 B1, lt_max_of_lt_left hA1, fun CE1 CE2 Cm h1 h2 h3 => ?_⟩
  obtain ⟨A2, hA2, h15⟩ := h15 CE1 CE2 Cm (le_trans (le_max_left _ _) h1) (le_trans (le_max_left _ _) h2)
    (le_trans (le_max_left _ _) h3)
  obtain ⟨B2, _, hT⟩ := hT CE1 CE2 (le_trans (le_max_right _ _) h1) (le_trans (le_max_right _ _) h2)
  have hCm : 0 ≤ Cm := le_trans hA1.le (le_trans (le_max_left _ _) h3)
  refine ⟨max A2 B2, lt_max_of_lt_left hA2, fun CH hCH => ?_⟩
  have ha := le_trans (le_max_left A2 B2) hCH
  have hb := le_trans (le_max_right A2 B2) hCH
  obtain ⟨Ckap, Ct, Cs, k1, k2, k3, hExt, h2Ext, _, _, _, hAlt2, hAlt3, h4Ext, hR2, _⟩ := h15 CH CH CH CH CH ha ha ha ha ha
  obtain ⟨hS1, ha1, ha3⟩ := hT CH CH CH CH CH hb hb hb hb hb
  obtain ⟨CA, hCA, hSt⟩ := hS1 Ckap (Cs + Ckap)
  have hconds1 : ∀ X : flipOneThree.Inst, flipOneThree.Conclusion1 D C₀ CH CH CH CH CH CE1 CE2 Cc CA X := fun X =>
    hSt X ⟨ha1 X, Joints.weight_condition_of_integral_form D X hT12, ha3 X, h.tKP1 D, h.tKP2 D, h.tKP3 D, h.tRES D, h.instanceClauseEight D X,
      Joints.extension_gives_ratio_bound D C₀ CH CH CH CH CH CE1 CE2 Cm Ckap Cc Cs X k1.le hCm hAlt2 h2Ext,
      Joints.fourth_extension_gives_ratio_bound D C₀ CH CH CH CH CH CE1 CE2 Cc X h4Ext,
      Joints.residue_bound_of_extension D C₀ CH CH CH CH CH CE1 CE2 Cc X hR2⟩
  exact ⟨CA, Ckap, Ct, Cs + Ckap, hCA, k1, k2, by linarith,
    Joints.bad_share_bound_of_extension D C₀ CH CA CE1 CE2 Cc hconds1,
    Joints.bad_share_of_extension_proposition D C₀ CH CA CE1 CE2 Cm Ckap Ct Cc hCA.le hExt,
    Joints.kappa_share_bound_of_extension D C₀ CH CE1 CE2 Cm Ckap Cc Cs k1.le hCm hAlt2 h2Ext,
    Joints.alternative_extension_gives_bound D C₀ CH CE1 CE2 Ct Cc hAlt3, first_theorem_tools_admitted h70 h D⟩
end Formalism.MainNotions.G
