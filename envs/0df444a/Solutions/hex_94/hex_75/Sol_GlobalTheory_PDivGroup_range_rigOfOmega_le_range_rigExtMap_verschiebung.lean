-- Prove2me | solution 1 for GlobalTheory.PDivGroup.range_rigOfOmega_le_range_rigExtMap_verschiebung
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:01:43.760993+00:00
-- url     : https://prove2.me/submissions/0005f7d8-7ecd-4ce4-8a4b-118e0535b962

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_36.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFinrankCotangentLeFinrankFrobeniusKernelQuoti
import Definitions.hex_f4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveFrobeniusPullbackCotangentModVerscStatement
import Definitions.hex_16.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelIdealOfAppEqZeroFieldStatement
import Definitions.hex_c3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeRigOfOmegaLeRangeRigExtMapVerschiebung
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_79.hex_87.Thm_GlobalTheory_AffineThickening_Lifts_sub_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_5c.hex_9e.Thm_GlobalTheory_PDivGroup_eq_zero_of_cob_eq_zero
import Theorems.hex_ed.hex_14.Thm_GlobalTheory_PDivGroup_omegaLevel_one_bijective
import Theorems.hex_f3.hex_64.Thm_GlobalTheory_PDivGroup_relFrob_comp_verschiebung
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_23.hex_e8.Thm_GlobalTheory_PDivGroup_vecExtMap_verschiebung
import Theorems.hex_9b.hex_b6.Thm_GlobalTheory_PDivGroup_verschiebung_comp_relFrob
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d6.hex_33.Thm_GlobalTheory_ShFam_Pad_GenId_Bdd_symm
import Theorems.hex_13.hex_b3.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_symm
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ea.hex_cd.Thm_GlobalTheory_T_exists_additive_frobeniusPullback_cotangent_mod_verschiebung
import Theorems.hex_46.hex_43.Thm_GlobalTheory_T_mem_kernel_ideal_of_app_eq_zero_field
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup
open GlobalTheory GlobalTheory.PDivGroup
namespace GlobalTheory.PDivGroup
theorem _root_.solution :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (h : (p : K) = 0) (G : PDivGroup p K),
      LinearMap.range (frobTwist h G).rigOfOmega ≤
        LinearMap.range (rigExtMap (verschiebung h G)) := by
  intro p _ K _ h G
  rintro _ ⟨w, rfl⟩
  obtain ⟨β, w', hβ, hd⟩ := GlobalTheory.T.exists_additive_frobeniusPullback_cotangent_mod_verschiebung p K h G (-(w.1 1))
  obtain ⟨-, c, B₀, -, hB₀, -, hB₀'⟩ := exists_of_cobOne_eq_zero hβ
  obtain ⟨B, hB⟩ : cocyclesMap (verschiebung h G) c ∈ LinearMap.range (frobTwist h G).cob :=
    (Submodule.Quotient.mk_eq_zero _).1
      (LinearMap.congr_fun (vecExtMap_verschiebung h G) (Submodule.Quotient.mk c))
  have h1 : funsMap (relFrob h G) B - B₀ = 0 := G.eq_zero_of_cob_eq_zero h (by
    rw [map_sub, ← cocyclesMap_cob, hB, hB₀, ← relFrob_comp_verschiebung h G, sub_eq_zero]
    exact Subtype.ext (funext fun _ => (pullTwo_comp _ _ _).symm))
  have h2 : (relFrob h G).app 1 (B.1 1 - β) = 0 := by
    rw [map_sub, ← hB₀']
    exact congrArg (fun z : G.funs => z.1 1) h1
  obtain ⟨w'', hw''⟩ := dUnit_mem_range_of_mem_kerIdeal _
    (GlobalTheory.T.mem_kernel_ideal_of_app_eq_zero_field p K _ _ (verschiebung h G) (relFrob h G) (verschiebung_comp_relFrob h G)
      (relFrob_comp_verschiebung h G) _ h2)
  obtain ⟨u, hu⟩ := G.omegaLevel_surjective 1 (w' + w'')
  have h3 : (frobTwist h G).dFun B = omegaMap _ _ (verschiebung h G) u - w :=
    ((frobTwist h G).omegaLevel_one_bijective h).1 (by
      rw [map_sub, omegaLevel_apply, omegaLevel_apply, omegaLevel_apply, omegaMap_val,
        ← omegaLevel_apply, ← omegaLevel_apply _ _ u, hu, map_add, hw'']
      change dUnit K (B.1 1) = _
      rw [dUnit, dUnit, map_sub, ← dUnit, ← dUnit, hd]
      abel)
  refine ⟨G.rigMk (c, u), ?_⟩
  rw [rigExtMap_mk]
  refine (Submodule.Quotient.eq _).2 ⟨B, Prod.ext ?_ ?_⟩
  · exact hB.trans (sub_zero _).symm
  · exact h3
end GlobalTheory.PDivGroup
