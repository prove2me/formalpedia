-- Prove2me | solution 1 for GlobalTheory.RowsAll.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T08:46:11.459757+00:00
-- url     : https://prove2.me/submissions/aa4e1973-e91a-4b5e-9a5e-b4066827c97f

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_be.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HarishChandraFinite_65ac4ed5c44bce9e
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_ce.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenGoodOfAdmissibilityStatement
import Definitions.hex_7f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EigenStringOfAgreementStatement
import Definitions.hex_55.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NonemptyJoinOfAgreementStatement
import Definitions.hex_f6.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaLiftSpacesRankConstAndLocalisationScalarsStatement
import Definitions.hex_eb.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PartsGiveDimensionStatement
import Definitions.hex_aa.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowsAOfJumpCountStatement
import Definitions.hex_b3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowsBAndLocalLiftsStatement
import Definitions.hex_07.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowsCOfLocalLiftsStatement
import Definitions.hex_5e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeNonzeroRecursionOfEigenStatement
import Definitions.hex_b6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RowsOfInputsAndJumps
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_44.hex_b3.Thm_Formalism_FourierDecayAlt_P_UnipotentUpperFacts_agree
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1
import Theorems.hex_74.hex_ea.Thm_GlobalTheory_NRows_Inputs_adm1
import Theorems.hex_36.hex_99.Thm_GlobalTheory_NRows_Inputs_e0loc
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_fe.hex_9a.Thm_GlobalTheory_NRows_Inputs_mtPar
import Theorems.hex_36.hex_4d.Thm_GlobalTheory_NRows_Inputs_typeNZ
import Theorems.hex_79.hex_49.Thm_GlobalTheory_RankTw_lamLoc
import Theorems.hex_09.hex_02.Thm_GlobalTheory_T_eigen_good_of_admissibility
import Theorems.hex_c0.hex_1d.Thm_GlobalTheory_T_eigen_string_of_agreement
import Theorems.hex_3c.hex_12.Thm_GlobalTheory_T_nonempty_join_of_agreement
import Theorems.hex_bf.hex_d8.Thm_GlobalTheory_T_parts_give_dimension
import Theorems.hex_62.hex_2e.Thm_GlobalTheory_T_rows_a_of_jump_count
import Theorems.hex_d1.hex_7a.Thm_GlobalTheory_T_rows_b_and_local_lifts
import Theorems.hex_f3.hex_39.Thm_GlobalTheory_T_rows_c_of_local_lifts
import Theorems.hex_34.hex_2e.Thm_GlobalTheory_T_thetaLiftSpaces_rank_const_and_localisation_scalars
import Theorems.hex_37.hex_6a.Thm_GlobalTheory_T_type_nonzero_recursion_of_eigen
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.RowsAll
namespace GlobalTheory.RowsAll
theorem _root_.solution : GlobalTheory.NRows.Hypotheses₂ → GlobalTheory.Published.HarishChandraFinite → GlobalTheory.Published.CuspRapidDecay → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (D : D7), GlobalTheory.NRows.Inputs hL D → JumpsCard D.nd D.naut → GlobalTheory.NRows.Rows D := by
  intro hP hHC hCusp hL D I hJ
  have a : GlobalTheory.NRows.RowsA D := GlobalTheory.T.rows_a_of_jump_count hP hL D I.P hJ
  obtain ⟨J⟩ := GlobalTheory.T.nonempty_join_of_agreement hHC hCusp hL D I.P I.X I.agree
  obtain ⟨lamLoc, rank⟩ := GlobalTheory.T.thetaLiftSpaces_rank_const_and_localisation_scalars D I.isot I.lam
  obtain ⟨b, trip⟩ := GlobalTheory.T.rows_b_and_local_lifts hP hL D I.P J a I.adm1 lamLoc
  have Conclusion1 : Formalism.MainNotions.SumRepresentations.Conclusion1 D := I.Conclusion1 (GlobalTheory.T.parts_give_dimension D) a b
  have c : GlobalTheory.NRows.RowsC D := GlobalTheory.T.rows_c_of_local_lifts hL D I.P J a b I.adm1 I.isot Conclusion1 trip
  refine ⟨a, b, c, fun i => ?_, rank⟩
  exact GlobalTheory.T.type_nonzero_recursion_of_eigen hL D I.P I.X I.agree I.typeNZ i
    (GlobalTheory.T.eigen_string_of_agreement hP.fin hL D I.P I.X I.agree Conclusion1.1 a.temp a.tieLab i)
    (GlobalTheory.T.eigen_good_of_admissibility hL D I.P I.X Conclusion1.1 a.tieLab I.mtPar I.adm1 a.tie0 b.a4 a.a5 I.e0loc I.e0read i)
end GlobalTheory.RowsAll
