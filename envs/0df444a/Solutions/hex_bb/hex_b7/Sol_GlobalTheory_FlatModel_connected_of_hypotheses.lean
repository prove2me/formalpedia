-- Prove2me | solution 1 for GlobalTheory.FlatModel.connected_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:08:00.882473+00:00
-- url     : https://prove2.me/submissions/3a3b8a1e-f07a-45ba-a925-d609be3dc4f9

import Mathlib
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapPairDetCovec
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_cf.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrExtensionStatement
import Definitions.hex_40.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeCompleteConnectedStatement
import Definitions.hex_16.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreConnectedOfProperStatement
import Definitions.hex_b6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreConnectedOfBaseChangeStatement
import Definitions.hex_15.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectednessStatementHolds
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_eb.hex_6b.Thm_GlobalTheory_T_base_change_complete_connected
import Theorems.hex_f4.hex_65.Thm_GlobalTheory_T_exists_complete_dvr_extension
import Theorems.hex_52.hex_f7.Thm_GlobalTheory_T_special_fibre_connected_of_base_change
import Theorems.hex_0f.hex_b8.Thm_GlobalTheory_T_special_fibre_connected_of_proper
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.FlatModel
open GlobalTheory GlobalTheory.FlatModel
namespace GlobalTheory.FlatModel
theorem _root_.solution (hP : GlobalTheory.CovTop.Hypotheses2) : ConnSt := by
  intro F _ _ V _ X s Xw hI _ hPr hF hG
  obtain ⟨O, _, _, _, _, φ, hφi, hφl⟩ := GlobalTheory.T.exists_complete_dvr_extension F V
  have hpr : IsProper s := by
    obtain ⟨N, c, hc, rfl⟩ := hPr
    have := isProper_str (↥V) N
    infer_instance
  have hc := GlobalTheory.T.base_change_complete_connected V O φ hφi hφl X s Xw hI hF hG
  have hsp := GlobalTheory.T.special_fibre_connected_of_proper hP.q18.1 O (pullback s (Spec.map (CommRingCat.ofHom φ))) (pullback.snd _ _) inferInstance hc
  exact GlobalTheory.T.special_fibre_connected_of_base_change V O φ hφl X s hsp
end GlobalTheory.FlatModel
