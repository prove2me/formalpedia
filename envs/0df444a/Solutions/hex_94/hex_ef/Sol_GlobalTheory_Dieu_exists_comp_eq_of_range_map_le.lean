-- Prove2me | solution 1 for GlobalTheory.Dieu.exists_comp_eq_of_range_map_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T04:58:30.71881+00:00
-- url     : https://prove2.me/submissions/40d3425f-304b-4641-9f6c-f06f3ba733ad

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_3c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittModuleLengthCompositionStatement
import Definitions.hex_48.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupIsConnOfIsogenyStatement
import Definitions.hex_f9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppSurjectiveOfOmegaMapSurjectiveConnectedStatement
import Definitions.hex_be.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentKernelEqCokerOmegaMapStatement
import Definitions.hex_4e.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupIsogenyBasicPropertiesStatement
import Definitions.hex_54.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupExistsFactorThroughIsogenyStatement
import Definitions.hex_32.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientKernelSupFrobeniusKernelStatement
import Definitions.hex_38.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientPDivGroupClosedSubgroupPTorsionStatement
import Definitions.hex_e0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqCounitOfHeightOneCotangentPullbackZeroStatement
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenousPDivGroupFinrankOmegaDualStatement
import Definitions.hex_ae.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneFunctorBaseFunctorPropertiesStatement
import Definitions.hex_b0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColengthRangeMapGeStatement
import Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaDieudonneModFrobeniusDifferentialsStatement
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorThroughIsogenyOfDieudonneRangeLe
import Theorems.hex_f3.hex_1d.Thm_GlobalTheory_Dieu_exists_comp_eq_of_colength
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_82.hex_02.Thm_GlobalTheory_T_isogenous_pDivGroup_finrank_omega_dual
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu
namespace GlobalTheory.Dieu
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (T : Theory p) (k : Type) [Field k]
    [CharP k p] [PerfectRing k p] (G Q H : PDivGroup p k) (q : G ⟶ Q) (f : G ⟶ H), G.IsConn →
    IsIsog q → LinearMap.range (T.map f) ≤ LinearMap.range (T.map q) → ∃ g : Q ⟶ H, q ≫ g = f := by
  intro p _ T k _ _ _ G Q H q f hG hq hfq
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (GlobalTheory.T.isogenous_pDivGroup_finrank_omega_dual p T k G Q q hq).2.1
  exact exists_comp_eq_of_colength p T k n G Q H q f hG hq hn.symm hfq
end GlobalTheory.Dieu
