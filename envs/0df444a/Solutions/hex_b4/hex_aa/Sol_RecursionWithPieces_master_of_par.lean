-- Prove2me | solution 1 for RecursionWithPieces.master_of_par
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:57:58.492874+00:00
-- url     : https://prove2.me/submissions/e948be8f-f3f9-4eba-aec5-794935a9c503

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_52.hex_15.Def_RecursionWithPieces_Defs
import Definitions.hex_7c.hex_0d.Def_ClauseBound_Gen_Defs
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Definitions.hex_b4.hex_b3.Def_GeneralPieces_Num_PartAUse
import Definitions.hex_72.hex_63.Def_GeneralPieces_Num_Asymptotic
import Definitions.hex_34.hex_8c.Def_UniformInK_Top_FallBack
import Definitions.hex_d2.hex_cd.Def_ClauseBound_MainBoth
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_e5.hex_9c.Def_ClauseBound_Gen_End
import Definitions.hex_9e.hex_39.Def_ClauseBound_Alg_Need
import Definitions.hex_0a.hex_cb.Def_RecursionWithPieces_Master
import Theorems.hex_7b.hex_53.Thm_ClauseBound_Alg_CertCount_mu_polyT2
import Theorems.hex_34.hex_3c.Thm_ClauseBound_Alg_CertCount_mu_unary2
import Theorems.hex_5a.hex_4c.Thm_ClauseBound_Alg_CertCount_rows_polyT2
import Theorems.hex_6c.hex_8f.Thm_ClauseBound_Alg_CertGridG_D_unary__6c8f65
import Theorems.hex_90.hex_cc.Thm_ClauseBound_Alg_CertGridG_K_unary
import Theorems.hex_4a.hex_07.Thm_ClauseBound_Alg_CertGridG_Nof_unary
import Theorems.hex_f2.hex_d5.Thm_ClauseBound_Alg_CertGridG_a_unary
import Theorems.hex_40.hex_69.Thm_ClauseBound_Alg_CertGridG_b_unary
import Theorems.hex_f0.hex_de.Thm_ClauseBound_Alg_CertGridG_c2_polyT
import Theorems.hex_49.hex_dd.Thm_ClauseBound_Alg_CertGridG_c2_unary
import Theorems.hex_96.hex_1f.Thm_ClauseBound_Alg_CertGridG_chkG_polyT
import Theorems.hex_d0.hex_0e.Thm_ClauseBound_Alg_CertGridG_d_unary
import Theorems.hex_1f.hex_31.Thm_ClauseBound_Alg_CertGridG_h_unary
import Theorems.hex_b8.hex_21.Thm_ClauseBound_Alg_CertGridG_heG_polyT
import Theorems.hex_d2.hex_d3.Thm_ClauseBound_Alg_CertGridG_nMemb_polyT
import Theorems.hex_46.hex_92.Thm_ClauseBound_Alg_CertGridG_nMemb_unary
import Theorems.hex_3f.hex_82.Thm_ClauseBound_Alg_CertGridG_nParts_polyT
import Theorems.hex_9a.hex_ff.Thm_ClauseBound_Alg_CertGridG_nParts_unary
import Theorems.hex_16.hex_86.Thm_ClauseBound_Alg_CertGridG_nRectG_polyT
import Theorems.hex_d0.hex_df.Thm_ClauseBound_Alg_CertGridG_nRectG_unary
import Theorems.hex_9b.hex_1f.Thm_ClauseBound_Alg_CertGridG_nodeG_polyT
import Theorems.hex_2b.hex_a5.Thm_ClauseBound_Alg_CertGridG_p_unary
import Theorems.hex_65.hex_34.Thm_ClauseBound_Alg_CertGridG_rectIxG_polyT
import Theorems.hex_4c.hex_06.Thm_ClauseBound_Alg_CertGridG_sqrt_polyT
import Theorems.hex_3d.hex_67.Thm_ClauseBound_Alg_CertGridG_sqrt_unary
import Theorems.hex_09.hex_6b.Thm_ClauseBound_Alg_CertGridG_thin_polyT
import Theorems.hex_1d.hex_8b.Thm_ClauseBound_Alg_CertGridG_tri_unary
import Theorems.hex_2e.hex_ce.Thm_ClauseBound_Alg_CertGridG_unary_ite
import Theorems.hex_4f.hex_4e.Thm_ClauseBound_Alg_CertGridG_unary_max
import Theorems.hex_a9.hex_03.Thm_ClauseBound_Alg_CertGridG_unary_min
import Theorems.hex_7a.hex_cd.Thm_ClauseBound_Alg_CertGridG_unary_mod
import Theorems.hex_3c.hex_ae.Thm_ClauseBound_Alg_CertTop_PtopK_unary
import Theorems.hex_52.hex_14.Thm_ClauseBound_Alg_CertTop_capF_unary3
import Theorems.hex_fd.hex_f9.Thm_ClauseBound_Alg_CertTop_fF_polyT3
import Theorems.hex_af.hex_f3.Thm_ClauseBound_Alg_CertTop_lamTopK_unary
import Theorems.hex_c2.hex_d8.Thm_ClauseBound_Alg_CertTop_linkB_polyT3
import Theorems.hex_a0.hex_3b.Thm_ClauseBound_Alg_CertTop_links_polyT3
import Theorems.hex_c7.hex_e0.Thm_ClauseBound_Alg_CertTop_litAt_polyT3
import Theorems.hex_00.hex_f6.Thm_ClauseBound_Alg_CertTop_locals_polyT3
import Theorems.hex_3d.hex_5b.Thm_ClauseBound_Alg_CertTop_root9_polyT
import Theorems.hex_d3.hex_fe.Thm_ClauseBound_Alg_CertTop_slotsOf_polyT3
import Theorems.hex_69.hex_e9.Thm_ClauseBound_Alg_CertTop_unary_max
import Theorems.hex_c1.hex_ed.Thm_ClauseBound_Alg_CertTop_unary_size
import Theorems.hex_cd.hex_99.Thm_ClauseBound_Alg_CertTop_varAt_polyT3
import Theorems.hex_93.hex_f8.Thm_ClauseBound_Alg_CertTop_wF_polyT3
import Theorems.hex_9b.hex_c6.Thm_ClauseBound_Alg_Need_stNeedG
import Theorems.hex_68.hex_61.Thm_ClauseBound_Both_rN_nonneg
import Theorems.hex_7f.hex_e5.Thm_ClauseBound_Both_rPow_nonneg
import Theorems.hex_b8.hex_ed.Thm_ClauseBound_Gen_End_alpha_mem
import Theorems.hex_7a.hex_a3.Thm_ClauseBound_Gen_End_le_rPow
import Theorems.hex_14.hex_fa.Thm_ClauseBound_Gen_Pick_next_polyT
import Theorems.hex_a5.hex_27.Thm_ClauseBound_Inst_Half_betF_polyT
import Theorems.hex_02.hex_0d.Thm_ClauseBound_Inst_Half_count_unary
import Theorems.hex_b9.hex_51.Thm_ClauseBound_Inst_Half_erase_polyT
import Theorems.hex_af.hex_b9.Thm_ClauseBound_Inst_Half_kfInit_polyT
import Theorems.hex_48.hex_f7.Thm_ClauseBound_Inst_Half_kfStep_polyT
import Theorems.hex_62.hex_04.Thm_ClauseBound_Inst_Half_lookT_polyT
import Theorems.hex_ad.hex_45.Thm_ClauseBound_Inst_Half_nopE_polyT
import Theorems.hex_3a.hex_99.Thm_ClauseBound_Inst_Half_oneT_polyT
import Theorems.hex_fa.hex_05.Thm_ClauseBound_Inst_Half_tabKF_polyT
import Theorems.hex_95.hex_b4.Thm_ClauseBound_Inst_Half_tabOp_polyT
import Theorems.hex_c3.hex_b1.Thm_ClauseBound_Inst_Half_zzF_polyT
import Theorems.hex_14.hex_ec.Thm_ClauseBound_Inst_Rec_ccF_polyT
import Theorems.hex_f8.hex_60.Thm_ClauseBound_Inst_Rec_chooseZ_polyT
import Theorems.hex_1b.hex_35.Thm_ClauseBound_Inst_Rec_factN_polyT
import Theorems.hex_4b.hex_ea.Thm_ClauseBound_Inst_Rec_fallZ_polyT
import Theorems.hex_f9.hex_5e.Thm_ClauseBound_Inst_Rec_linF_polyT
import Theorems.hex_4b.hex_1d.Thm_ClauseBound_Inst_Rec_muF_polyT
import Theorems.hex_6f.hex_c0.Thm_ClauseBound_Inst_Rec_muF_unary
import Theorems.hex_6f.hex_97.Thm_ClauseBound_Inst_Rec_nbF_polyT
import Theorems.hex_df.hex_90.Thm_ClauseBound_Inst_Rec_nbF_unary
import Theorems.hex_10.hex_60.Thm_ClauseBound_Inst_Rec_nblk_polyT
import Theorems.hex_ea.hex_1b.Thm_ClauseBound_Inst_Rec_nblk_unary
import Theorems.hex_0c.hex_58.Thm_ClauseBound_Inst_Rec_phiF_polyT
import Theorems.hex_12.hex_a2.Thm_ClauseBound_Inst_Rec_powZ_polyT
import Theorems.hex_08.hex_e0.Thm_ClauseBound_Inst_Rec_qqF_polyT
import Theorems.hex_f6.hex_81.Thm_ClauseBound_Inst_Rec_sgnZ_polyT
import Theorems.hex_e1.hex_c4.Thm_ClauseBound_Inst_Rec_unary_min_right
import Theorems.hex_8c.hex_bc.Thm_ClauseBound_ParityChecks_CertNum_colOf_polyT
import Theorems.hex_d7.hex_38.Thm_ClauseBound_ParityChecks_CertNum_colOf_unary
import Theorems.hex_f7.hex_8b.Thm_ClauseBound_ParityChecks_MasterOL_le_rN
import Theorems.hex_86.hex_08.Thm_ClauseBound_TopN_Arith_root17_spec
import Theorems.hex_5a.hex_46.Thm_ClauseBound_TopN_Cert_PbN_unary
import Theorems.hex_83.hex_00.Thm_ClauseBound_TopN_Cert_UbN_unary
import Theorems.hex_cb.hex_ff.Thm_ClauseBound_TopN_Cert_betaN_unary
import Theorems.hex_81.hex_02.Thm_ClauseBound_TopN_Cert_blockN_unary
import Theorems.hex_ee.hex_70.Thm_ClauseBound_TopN_Cert_layersN_unary
import Theorems.hex_0a.hex_dc.Thm_ClauseBound_TopN_Cert_root17_polyT
import Theorems.hex_b9.hex_ae.Thm_CountKSatRate_Cert_polyT_stepCU
import Theorems.hex_3e.hex_d6.Thm_CountKSat_ProgC_pick_spec
import Theorems.hex_9b.hex_24.Thm_GeneralPieces_Chain_stChain2
import Theorems.hex_93.hex_b8.Thm_GeneralPieces_K_idx
import Theorems.hex_9e.hex_c3.Thm_GeneralPieces_PartAUse_e_le_rPow
import Theorems.hex_ec.hex_c7.Thm_GeneralPieces_PartAUse_e_mul_le
import Theorems.hex_0b.hex_c5.Thm_GeneralPieces_PartAUse_inv_two_pow_le_e
import Theorems.hex_b1.hex_d7.Thm_GeneralPieces_PartAUse_two_pow_le_div
import Theorems.hex_7d.hex_0b.Thm_GeneralPieces_PartA_thmRunningTime_a
import Theorems.hex_c2.hex_20.Thm_GeneralPieces_PartD_alpha_mem
import Theorems.hex_13.hex_00.Thm_GeneralPieces_Trim_length_bitsOf
import Theorems.hex_eb.hex_3e.Thm_GeneralPieces_Trim_length_rep
import Theorems.hex_bc.hex_37.Thm_GeneralPieces_pick_spec
import Theorems.hex_66.hex_ed.Thm_GeneralPieces_seq_of_pick
import Theorems.hex_5c.hex_37.Thm_GeneralPieces_solveG2
import Theorems.hex_91.hex_3a.Thm_GeneralPieces_solver_poly
import Theorems.hex_e1.hex_31.Thm_GeneralPieces_stRate2
import Theorems.hex_0e.hex_1b.Thm_GeneralPieces_thmRunningTime_a
import Theorems.hex_01.hex_c7.Thm_Groundwork_DecodeK_clauseDec_polyT
import Theorems.hex_23.hex_71.Thm_Groundwork_Decode_clauseDec_polyT
import Theorems.hex_47.hex_d6.Thm_Groundwork_Decode_slotDec_polyT
import Theorems.hex_41.hex_05.Thm_Groundwork_Decode_width_polyT
import Theorems.hex_5b.hex_3c.Thm_Groundwork_Host_upd_none
import Theorems.hex_c2.hex_4d.Thm_Groundwork_Host_withIO_none
import Theorems.hex_69.hex_76.Thm_Groundwork_Host_withIO_some
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_59.hex_74.Thm_Groundwork_PolyT_any
import Theorems.hex_e1.hex_e4.Thm_Groundwork_PolyT_comp
import Theorems.hex_2e.hex_bb.Thm_Groundwork_PolyT_const
import Theorems.hex_87.hex_51.Thm_Groundwork_PolyT_contains
import Theorems.hex_6c.hex_05.Thm_Groundwork_PolyT_count
import Theorems.hex_89.hex_c0.Thm_Groundwork_PolyT_countP
import Theorems.hex_b7.hex_1b.Thm_Groundwork_PolyT_decide_mem
import Theorems.hex_ea.hex_34.Thm_Groundwork_PolyT_dedup
import Theorems.hex_be.hex_1b.Thm_Groundwork_PolyT_div
import Theorems.hex_19.hex_d9.Thm_Groundwork_PolyT_div_pow
import Theorems.hex_fd.hex_6b.Thm_Groundwork_PolyT_dropWhile
import Theorems.hex_c6.hex_24.Thm_Groundwork_PolyT_elem
import Theorems.hex_f6.hex_ab.Thm_Groundwork_PolyT_filter
import Theorems.hex_c4.hex_a6.Thm_Groundwork_PolyT_filterMap
import Theorems.hex_62.hex_e5.Thm_Groundwork_PolyT_flatMap
import Theorems.hex_09.hex_31.Thm_Groundwork_PolyT_fst
import Theorems.hex_df.hex_ff.Thm_Groundwork_PolyT_idxOf
import Theorems.hex_77.hex_da.Thm_Groundwork_PolyT_length
import Theorems.hex_b7.hex_d3.Thm_Groundwork_PolyT_map
import Theorems.hex_36.hex_ba.Thm_Groundwork_PolyT_mod
import Theorems.hex_aa.hex_43.Thm_Groundwork_PolyT_mul
import Theorems.hex_81.hex_72.Thm_Groundwork_PolyT_optionElim
import Theorems.hex_4d.hex_f9.Thm_Groundwork_PolyT_pow_const
import Theorems.hex_85.hex_f5.Thm_Groundwork_PolyT_prodMk
import Theorems.hex_60.hex_b3.Thm_Groundwork_PolyT_product
import Theorems.hex_f6.hex_28.Thm_Groundwork_PolyT_snd
import Theorems.hex_0a.hex_8c.Thm_Groundwork_PolyT_sprod
import Theorems.hex_fa.hex_16.Thm_Groundwork_PolyT_sum
import Theorems.hex_36.hex_72.Thm_Groundwork_PolyT_sumElim
import Theorems.hex_19.hex_1d.Thm_Groundwork_PolyT_takeWhile
import Theorems.hex_21.hex_44.Thm_Groundwork_PolyT_testBit
import Theorems.hex_10.hex_38.Thm_Groundwork_Prog_Count_linkB_polyT
import Theorems.hex_6a.hex_72.Thm_Groundwork_Prog_Count_links_polyT
import Theorems.hex_47.hex_80.Thm_Groundwork_Prog_Count_litAt_polyT
import Theorems.hex_4b.hex_20.Thm_Groundwork_Prog_Count_locals_polyT
import Theorems.hex_b4.hex_ca.Thm_Groundwork_Prog_Count_mu_polyT
import Theorems.hex_f7.hex_0e.Thm_Groundwork_Prog_Count_rows_polyT
import Theorems.hex_dd.hex_8b.Thm_Groundwork_Prog_Count_slotsOf_polyT
import Theorems.hex_75.hex_d5.Thm_Groundwork_Prog_Count_varAt_polyT
import Theorems.hex_b6.hex_87.Thm_Groundwork_Prog_NetE_Pc_polyT
import Theorems.hex_b3.hex_93.Thm_Groundwork_Prog_NetE_betaC_polyT
import Theorems.hex_da.hex_cd.Thm_Groundwork_Prog_NetE_capWord_polyT
import Theorems.hex_1e.hex_93.Thm_Groundwork_Prog_NetE_cap_polyT
import Theorems.hex_1f.hex_c2.Thm_Groundwork_Prog_NetE_col_polyT
import Theorems.hex_79.hex_49.Thm_Groundwork_Prog_NetE_lAt_polyT
import Theorems.hex_10.hex_d3.Thm_Groundwork_Prog_NetE_labOf_polyT
import Theorems.hex_3b.hex_7c.Thm_Groundwork_Prog_NetE_lbLen_polyT
import Theorems.hex_dc.hex_3c.Thm_Groundwork_Prog_NetE_lbLens_polyT
import Theorems.hex_77.hex_13.Thm_Groundwork_Prog_NetE_members_polyT
import Theorems.hex_33.hex_8d.Thm_Groundwork_Prog_NetE_n_polyT
import Theorems.hex_56.hex_ce.Thm_Groundwork_Prog_NetE_prs_polyT
import Theorems.hex_fd.hex_14.Thm_Groundwork_Prog_NetE_stLens_polyT
import Theorems.hex_80.hex_ea.Thm_Groundwork_Prog_NetE_zA_polyT
import Theorems.hex_2a.hex_40.Thm_Groundwork_Prog_NetE_zAt_polyT
import Theorems.hex_76.hex_45.Thm_Groundwork_Prog_NetE_zOf_polyT
import Theorems.hex_b0.hex_2c.Thm_Groundwork_Sparsify_polyT_addP
import Theorems.hex_7b.hex_03.Thm_Groundwork_Sparsify_polyT_canonP
import Theorems.hex_a4.hex_b1.Thm_Groundwork_Sparsify_polyT_greedyP
import Theorems.hex_3e.hex_2d.Thm_Groundwork_Sparsify_polyT_litsOf
import Theorems.hex_58.hex_56.Thm_Groundwork_Sparsify_polyT_minusP
import Theorems.hex_05.hex_42.Thm_Groundwork_Sparsify_polyT_overP
import Theorems.hex_3c.hex_94.Thm_Groundwork_Sparsify_polyT_pickP
import Theorems.hex_96.hex_37.Thm_Groundwork_Sparsify_polyT_redP
import Theorems.hex_b7.hex_fd.Thm_Groundwork_Sparsify_polyT_rootP
import Theorems.hex_ab.hex_e9.Thm_Groundwork_Sparsify_polyT_stepP
import Theorems.hex_6d.hex_ae.Thm_Groundwork_Sparsify_polyT_subP
import Theorems.hex_12.hex_0b.Thm_Groundwork_TM_Run_trans
import Theorems.hex_63.hex_93.Thm_Groundwork_TM_beq_LR
import Theorems.hex_70.hex_73.Thm_Groundwork_TM_beq_RL
import Theorems.hex_19.hex_94.Thm_Groundwork_TM_beq_bL
import Theorems.hex_df.hex_01.Thm_Groundwork_TM_beq_bR
import Theorems.hex_e0.hex_f7.Thm_Groundwork_TM_length_mirror
import Theorems.hex_36.hex_f5.Thm_Groundwork_TM_st4_cnt
import Theorems.hex_f8.hex_6c.Thm_Groundwork_TM_st4_src
import Theorems.hex_f3.hex_a3.Thm_Groundwork_TM_st4_t1
import Theorems.hex_74.hex_94.Thm_Groundwork_TM_st4_t2
import Theorems.hex_4b.hex_17.Thm_Groundwork_TM_st_a
import Theorems.hex_68.hex_c2.Thm_Groundwork_TM_st_b
import Theorems.hex_90.hex_2a.Thm_Groundwork_TM_st_cnt
import Theorems.hex_d9.hex_56.Thm_Groundwork_TM_st_main
import Theorems.hex_7c.hex_f2.Thm_Groundwork_TM_upd4_cnt
import Theorems.hex_53.hex_c1.Thm_Groundwork_TM_upd4_src
import Theorems.hex_82.hex_28.Thm_Groundwork_TM_upd4_t1
import Theorems.hex_d2.hex_7d.Thm_Groundwork_TM_upd4_t2
import Theorems.hex_07.hex_ae.Thm_Groundwork_TM_upd_a
import Theorems.hex_88.hex_98.Thm_Groundwork_TM_upd_b
import Theorems.hex_d5.hex_c4.Thm_Groundwork_TM_upd_main
import Theorems.hex_a6.hex_56.Thm_Groundwork_TM_update_withIO
import Theorems.hex_aa.hex_0a.Thm_Groundwork_block_polyT
import Theorems.hex_33.hex_d3.Thm_Groundwork_digit_polyT
import Theorems.hex_cf.hex_4e.Thm_Groundwork_length_toWord
import Theorems.hex_37.hex_fd.Thm_Groundwork_mem_words
import Theorems.hex_6d.hex_3a.Thm_Groundwork_query0_polyT
import Theorems.hex_ad.hex_2f.Thm_Groundwork_size_bool
import Theorems.hex_55.hex_28.Thm_Groundwork_size_inl
import Theorems.hex_f0.hex_c4.Thm_Groundwork_size_inr
import Theorems.hex_30.hex_8d.Thm_Groundwork_size_int
import Theorems.hex_53.hex_6b.Thm_Groundwork_size_list
import Theorems.hex_6a.hex_ca.Thm_Groundwork_size_nat
import Theorems.hex_c3.hex_ba.Thm_Groundwork_size_none
import Theorems.hex_4a.hex_26.Thm_Groundwork_size_prod
import Theorems.hex_96.hex_2b.Thm_Groundwork_size_some
import Theorems.hex_88.hex_ee.Thm_Groundwork_size_unit
import Theorems.hex_c7.hex_60.Thm_Groundwork_tri_polyT
import Theorems.hex_a4.hex_74.Thm_P2M_Groundwork_PolyT_chunks__bc5b8682856d
import Theorems.hex_c4.hex_6c.Thm_P2M_Groundwork_PolyT_cond__4c673073da15
import Theorems.hex_f7.hex_fc.Thm_P2M_Groundwork_PolyT_cons__3a60f43a3b86
import Theorems.hex_a0.hex_24.Thm_P2M_Groundwork_PolyT_find__e812ffd764ea
import Theorems.hex_fa.hex_04.Thm_P2M_Groundwork_PolyT_id__1c5d0f44cc8f
import Theorems.hex_88.hex_8b.Thm_P2M_Groundwork_PolyT_inl__78f4b62d65a1
import Theorems.hex_79.hex_df.Thm_P2M_Groundwork_PolyT_inr__53ca1f30b2d3
import Theorems.hex_d2.hex_e5.Thm_P2M_Groundwork_PolyT_ite__226169acf219
import Theorems.hex_3f.hex_d1.Thm_P2M_Groundwork_PolyT_log2__935ea318e2e8
import Theorems.hex_7a.hex_a9.Thm_P2M_Groundwork_PolyT_ofWord__0eb069943014
import Theorems.hex_6f.hex_03.Thm_P2M_Groundwork_PolyT_size__c8c8eb1b342f
import Theorems.hex_cc.hex_6e.Thm_P2M_Groundwork_PolyT_some__e6a32bd6af45
import Theorems.hex_dd.hex_b9.Thm_PaddedDescent_F_CertGrid_look_polyT
import Theorems.hex_16.hex_fb.Thm_PaddedDescent_F_CertGrid_nRect_polyT
import Theorems.hex_22.hex_ad.Thm_PaddedDescent_F_CertGrid_nRect_unary
import Theorems.hex_43.hex_d1.Thm_PaddedDescent_F_CertGrid_priceCol_polyT
import Theorems.hex_5a.hex_6e.Thm_PaddedDescent_F_CertGrid_priceRow_polyT
import Theorems.hex_67.hex_27.Thm_PaddedDescent_F_CertGrid_sideCtx_polyT
import Theorems.hex_8e.hex_c1.Thm_PaddedDescent_F_CertNet_Pc2
import Theorems.hex_15.hex_44.Thm_PaddedDescent_F_CertNet_UcU
import Theorems.hex_c6.hex_49.Thm_PaddedDescent_F_CertNet_betaC2
import Theorems.hex_97.hex_7d.Thm_PaddedDescent_F_CertNet_betaCU
import Theorems.hex_a6.hex_80.Thm_PaddedDescent_F_CertNet_capP
import Theorems.hex_c2.hex_7d.Thm_PaddedDescent_F_CertNet_capU
import Theorems.hex_ca.hex_98.Thm_PaddedDescent_F_CertNet_col2
import Theorems.hex_96.hex_1f.Thm_PaddedDescent_F_CertNet_goodB2
import Theorems.hex_24.hex_69.Thm_PaddedDescent_F_CertNet_isOne2
import Theorems.hex_d2.hex_24.Thm_PaddedDescent_F_CertNet_isPsi2
import Theorems.hex_63.hex_3f.Thm_PaddedDescent_F_CertNet_isW2
import Theorems.hex_9a.hex_e9.Thm_PaddedDescent_F_CertNet_lAt2
import Theorems.hex_1f.hex_18.Thm_PaddedDescent_F_CertNet_labOf2
import Theorems.hex_ee.hex_7c.Thm_PaddedDescent_F_CertNet_lbLen2
import Theorems.hex_e3.hex_2e.Thm_PaddedDescent_F_CertNet_lbLens2
import Theorems.hex_e7.hex_51.Thm_PaddedDescent_F_CertNet_look_polyT
import Theorems.hex_76.hex_1c.Thm_PaddedDescent_F_CertNet_members2
import Theorems.hex_9c.hex_7f.Thm_PaddedDescent_F_CertNet_nLab2
import Theorems.hex_c1.hex_ce.Thm_PaddedDescent_F_CertNet_nP
import Theorems.hex_fb.hex_47.Thm_PaddedDescent_F_CertNet_nStates2
import Theorems.hex_4b.hex_09.Thm_PaddedDescent_F_CertNet_nU
import Theorems.hex_4c.hex_13.Thm_PaddedDescent_F_CertNet_prs2
import Theorems.hex_36.hex_be.Thm_PaddedDescent_F_CertNet_qF2
import Theorems.hex_c7.hex_fa.Thm_PaddedDescent_F_CertNet_qP12
import Theorems.hex_87.hex_a0.Thm_PaddedDescent_F_CertNet_qP22
import Theorems.hex_be.hex_6e.Thm_PaddedDescent_F_CertNet_qW2
import Theorems.hex_8f.hex_f2.Thm_PaddedDescent_F_CertNet_rowSumU
import Theorems.hex_09.hex_e7.Thm_PaddedDescent_F_CertNet_stLenU
import Theorems.hex_3d.hex_97.Thm_PaddedDescent_F_CertNet_stLens2
import Theorems.hex_a8.hex_ab.Thm_PaddedDescent_F_CertNet_validB2
import Theorems.hex_2c.hex_8e.Thm_PaddedDescent_F_CertNet_zA2
import Theorems.hex_48.hex_51.Thm_PaddedDescent_F_CertNet_zAt2
import Theorems.hex_fc.hex_a0.Thm_PaddedDescent_F_CertNet_zOf2
import Theorems.hex_56.hex_23.Thm_PaddedDescent_F_CertSide_botF2
import Theorems.hex_28.hex_fd.Thm_PaddedDescent_F_CertSide_c2P
import Theorems.hex_6b.hex_db.Thm_PaddedDescent_F_CertSide_c2U
import Theorems.hex_54.hex_49.Thm_PaddedDescent_F_CertSide_cutF2
import Theorems.hex_4a.hex_cf.Thm_PaddedDescent_F_CertSide_he2
import Theorems.hex_e9.hex_f3.Thm_PaddedDescent_F_CertSide_itemF2
import Theorems.hex_11.hex_b8.Thm_PaddedDescent_F_CertSide_look2
import Theorems.hex_b6.hex_76.Thm_PaddedDescent_F_CertSide_node2
import Theorems.hex_58.hex_7a.Thm_PaddedDescent_F_CertSide_rectDig2
import Theorems.hex_4e.hex_ae.Thm_PaddedDescent_F_CertSide_rectIx2
import Theorems.hex_77.hex_ee.Thm_PaddedDescent_F_CertSide_rectLen2
import Theorems.hex_d0.hex_4e.Thm_PaddedDescent_F_CertSide_sideChk2
import Theorems.hex_9a.hex_60.Thm_PaddedDescent_F_CertSide_sideChunk2
import Theorems.hex_4f.hex_bb.Thm_PaddedDescent_F_CertSide_sideEdges2
import Theorems.hex_a5.hex_1d.Thm_PaddedDescent_F_CertSide_sideLabels2
import Theorems.hex_aa.hex_c3.Thm_PaddedDescent_F_CertTop_betaOf_unary
import Theorems.hex_a9.hex_40.Thm_PaddedDescent_F_CertTop_capOf_unary
import Theorems.hex_4c.hex_e3.Thm_PaddedDescent_F_CertTop_depthOf_unary
import Theorems.hex_c9.hex_06.Thm_PaddedDescent_F_CertTop_gU_polyT
import Theorems.hex_9e.hex_3e.Thm_PaddedDescent_F_CertTop_layersOf_unary
import Theorems.hex_3d.hex_ce.Thm_PaddedDescent_F_CertTop_mulU_polyT
import Theorems.hex_13.hex_50.Thm_PaddedDescent_F_CertTop_polyT_pickKU
import Theorems.hex_e6.hex_44.Thm_PaddedDescent_F_CertTop_polyT_stepKU
import Theorems.hex_a9.hex_e1.Thm_PaddedDescent_F_CertTop_polyT_theta
import Theorems.hex_5c.hex_16.Thm_PaddedDescent_F_CertTop_sOf_polyT
import Theorems.hex_2f.hex_35.Thm_PaddedDescent_F_CertTop_sOf_unary
import Theorems.hex_1e.hex_b4.Thm_PaddedDescent_F_CertTop_sqU_polyT
import Theorems.hex_14.hex_ea.Thm_PaddedDescent_F_CertTop_tauOf_unary
import Theorems.hex_07.hex_d5.Thm_PaddedDescent_F_CertTop_two_pow_betaOf_unary
import Theorems.hex_b8.hex_f9.Thm_PaddedDescent_F_Mark_Cert_adm_polyT
import Theorems.hex_c6.hex_81.Thm_PaddedDescent_F_Mark_Cert_clAt_polyT
import Theorems.hex_c3.hex_cd.Thm_PaddedDescent_F_Mark_Cert_cls_polyT
import Theorems.hex_00.hex_27.Thm_PaddedDescent_F_Mark_Cert_enc_polyT
import Theorems.hex_39.hex_59.Thm_PaddedDescent_F_Mark_Cert_linkB_polyT
import Theorems.hex_5a.hex_ff.Thm_PaddedDescent_F_Mark_Cert_mW1_polyT
import Theorems.hex_93.hex_44.Thm_PaddedDescent_F_Mark_Cert_mW2_polyT
import Theorems.hex_ba.hex_4e.Thm_PaddedDescent_F_Mark_Cert_mW2l_polyT
import Theorems.hex_f6.hex_9b.Thm_PaddedDescent_F_Mark_Cert_mW3_polyT
import Theorems.hex_2e.hex_47.Thm_PaddedDescent_F_Mark_Cert_mW4_polyT
import Theorems.hex_3e.hex_23.Thm_PaddedDescent_F_Mark_Cert_mW_polyT
import Theorems.hex_b4.hex_cf.Thm_PaddedDescent_F_Mark_Cert_mWs_polyT
import Theorems.hex_d1.hex_c6.Thm_PaddedDescent_F_Mark_Cert_mark_polyT
import Theorems.hex_e6.hex_94.Thm_PaddedDescent_F_Mark_Cert_mcap_unary
import Theorems.hex_fb.hex_ea.Thm_PaddedDescent_F_Mark_Cert_mlab_polyT
import Theorems.hex_a8.hex_ed.Thm_PaddedDescent_F_Mark_Cert_mu_polyT
import Theorems.hex_08.hex_94.Thm_PaddedDescent_F_Mark_Cert_mu_unary
import Theorems.hex_81.hex_83.Thm_PaddedDescent_F_Mark_Cert_ownB_polyT
import Theorems.hex_dc.hex_14.Thm_PaddedDescent_F_Mark_Cert_qv_polyT
import Theorems.hex_9c.hex_fc.Thm_PaddedDescent_F_Mark_Cert_qv_unary
import Theorems.hex_1d.hex_37.Thm_PaddedDescent_F_Mark_Cert_sign_polyT
import Theorems.hex_9b.hex_20.Thm_PaddedDescent_F_Mark_Cert_str_polyT
import Theorems.hex_58.hex_02.Thm_PaddedDescent_F_Mark_Cert_tchB_polyT
import Theorems.hex_54.hex_c5.Thm_PaddedDescent_F_Mark_Cert_tch_polyT
import Theorems.hex_9f.hex_86.Thm_PaddedDescent_F_Mark_Cert_tst_polyT
import Theorems.hex_19.hex_98.Thm_PaddedDescent_F_cap_polyT
import Theorems.hex_8f.hex_ab.Thm_UniformInK_fallBack_rN_of
import Theorems.hex_7c.hex_f9.Thm_WidthK_Prog_polyT_heartsP
import Theorems.hex_bc.hex_a4.Thm_WidthK_Prog_polyT_maskP
import Theorems.hex_90.hex_57.Thm_WidthK_Prog_polyT_pickK
import Theorems.hex_00.hex_1a.Thm_WidthK_Prog_polyT_stepK
import Theorems.hex_51.hex_6a.Thm_WidthK_Prog_polyT_tryT
attribute [local fun_prop] ClauseBound.Alg.CertCount.mu_polyT2
attribute [local fun_prop] ClauseBound.Alg.CertCount.mu_unary2
attribute [local fun_prop] ClauseBound.Alg.CertCount.rows_polyT2
attribute [local fun_prop] ClauseBound.Alg.CertGridG.D_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.K_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.Nof_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.a_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.b_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.c2_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.c2_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.chkG_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.d_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.h_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.heG_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nMemb_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nMemb_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nParts_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nParts_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nRectG_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nRectG_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.nodeG_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.p_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.rectIxG_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.sqrt_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.sqrt_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.thin_polyT
attribute [local fun_prop] ClauseBound.Alg.CertGridG.tri_unary
attribute [local fun_prop] ClauseBound.Alg.CertGridG.unary_ite
attribute [local fun_prop] ClauseBound.Alg.CertGridG.unary_max
attribute [local fun_prop] ClauseBound.Alg.CertGridG.unary_min
attribute [local fun_prop] ClauseBound.Alg.CertGridG.unary_mod
attribute [local fun_prop] ClauseBound.Alg.CertTop.PtopK_unary
attribute [local fun_prop] ClauseBound.Alg.CertTop.capF_unary3
attribute [local fun_prop] ClauseBound.Alg.CertTop.fF_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.lamTopK_unary
attribute [local fun_prop] ClauseBound.Alg.CertTop.linkB_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.links_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.litAt_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.locals_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.root9_polyT
attribute [local fun_prop] ClauseBound.Alg.CertTop.slotsOf_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.unary_max
attribute [local fun_prop] ClauseBound.Alg.CertTop.unary_size
attribute [local fun_prop] ClauseBound.Alg.CertTop.varAt_polyT3
attribute [local fun_prop] ClauseBound.Alg.CertTop.wF_polyT3
attribute [local fun_prop] ClauseBound.Gen.Pick.next_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.betF_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.count_unary
attribute [local fun_prop] ClauseBound.Inst.Half.erase_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.kfInit_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.kfStep_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.lookT_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.nopE_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.oneT_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.tabKF_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.tabOp_polyT
attribute [local fun_prop] ClauseBound.Inst.Half.zzF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.ccF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.chooseZ_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.factN_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.fallZ_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.linF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.muF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.muF_unary
attribute [local fun_prop] ClauseBound.Inst.Rec.nbF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.nbF_unary
attribute [local fun_prop] ClauseBound.Inst.Rec.nblk_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.nblk_unary
attribute [local fun_prop] ClauseBound.Inst.Rec.phiF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.powZ_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.qqF_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.sgnZ_polyT
attribute [local fun_prop] ClauseBound.Inst.Rec.unary_min_right
attribute [local fun_prop] ClauseBound.ParityChecks.CertNum.colOf_polyT
attribute [local fun_prop] ClauseBound.ParityChecks.CertNum.colOf_unary
attribute [local fun_prop] ClauseBound.TopN.Cert.PbN_unary
attribute [local fun_prop] ClauseBound.TopN.Cert.UbN_unary
attribute [local fun_prop] ClauseBound.TopN.Cert.betaN_unary
attribute [local fun_prop] ClauseBound.TopN.Cert.blockN_unary
attribute [local fun_prop] ClauseBound.TopN.Cert.layersN_unary
attribute [local fun_prop] ClauseBound.TopN.Cert.root17_polyT
attribute [local fun_prop] CountKSatRate.Cert.polyT_stepCU
attribute [local fun_prop] Groundwork.Decode.clauseDec_polyT
attribute [local fun_prop] Groundwork.Decode.slotDec_polyT
attribute [local fun_prop] Groundwork.Decode.width_polyT
attribute [local fun_prop] Groundwork.DecodeK.clauseDec_polyT
attribute [local fun_prop] Groundwork.PolyT.all
attribute [local fun_prop] Groundwork.PolyT.any
attribute [local fun_prop] Groundwork.PolyT.comp
attribute [local fun_prop] Groundwork.PolyT.const
attribute [local fun_prop] Groundwork.PolyT.contains
attribute [local fun_prop] Groundwork.PolyT.count
attribute [local fun_prop] Groundwork.PolyT.countP
attribute [local fun_prop] Groundwork.PolyT.decide_mem
attribute [local fun_prop] Groundwork.PolyT.dedup
attribute [local fun_prop] Groundwork.PolyT.div
attribute [local fun_prop] Groundwork.PolyT.div_pow
attribute [local fun_prop] Groundwork.PolyT.dropWhile
attribute [local fun_prop] Groundwork.PolyT.elem
attribute [local fun_prop] Groundwork.PolyT.filter
attribute [local fun_prop] Groundwork.PolyT.filterMap
attribute [local fun_prop] Groundwork.PolyT.flatMap
attribute [local fun_prop] Groundwork.PolyT.fst
attribute [local fun_prop] Groundwork.PolyT.idxOf
attribute [local fun_prop] Groundwork.PolyT.length
attribute [local fun_prop] Groundwork.PolyT.map
attribute [local fun_prop] Groundwork.PolyT.mod
attribute [local fun_prop] Groundwork.PolyT.mul
attribute [local fun_prop] Groundwork.PolyT.optionElim
attribute [local fun_prop] Groundwork.PolyT.pow_const
attribute [local fun_prop] Groundwork.PolyT.prodMk
attribute [local fun_prop] Groundwork.PolyT.product
attribute [local fun_prop] Groundwork.PolyT.snd
attribute [local fun_prop] Groundwork.PolyT.sprod
attribute [local fun_prop] Groundwork.PolyT.sum
attribute [local fun_prop] Groundwork.PolyT.sumElim
attribute [local fun_prop] Groundwork.PolyT.takeWhile
attribute [local fun_prop] Groundwork.PolyT.testBit
attribute [local fun_prop] Groundwork.Prog.Count.linkB_polyT
attribute [local fun_prop] Groundwork.Prog.Count.links_polyT
attribute [local fun_prop] Groundwork.Prog.Count.litAt_polyT
attribute [local fun_prop] Groundwork.Prog.Count.locals_polyT
attribute [local fun_prop] Groundwork.Prog.Count.mu_polyT
attribute [local fun_prop] Groundwork.Prog.Count.rows_polyT
attribute [local fun_prop] Groundwork.Prog.Count.slotsOf_polyT
attribute [local fun_prop] Groundwork.Prog.Count.varAt_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.Pc_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.betaC_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.capWord_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.cap_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.col_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.lAt_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.labOf_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.lbLen_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.lbLens_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.members_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.n_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.prs_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.stLens_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.zA_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.zAt_polyT
attribute [local fun_prop] Groundwork.Prog.NetE.zOf_polyT
attribute [local fun_prop] Groundwork.Sparsify.polyT_addP
attribute [local fun_prop] Groundwork.Sparsify.polyT_canonP
attribute [local fun_prop] Groundwork.Sparsify.polyT_greedyP
attribute [local fun_prop] Groundwork.Sparsify.polyT_litsOf
attribute [local fun_prop] Groundwork.Sparsify.polyT_minusP
attribute [local fun_prop] Groundwork.Sparsify.polyT_overP
attribute [local fun_prop] Groundwork.Sparsify.polyT_pickP
attribute [local fun_prop] Groundwork.Sparsify.polyT_redP
attribute [local fun_prop] Groundwork.Sparsify.polyT_rootP
attribute [local fun_prop] Groundwork.Sparsify.polyT_stepP
attribute [local fun_prop] Groundwork.Sparsify.polyT_subP
attribute [local fun_prop] Groundwork.block_polyT
attribute [local fun_prop] Groundwork.digit_polyT
attribute [local fun_prop] Groundwork.query0_polyT
attribute [local fun_prop] Groundwork.tri_polyT
attribute [local fun_prop] P2M_Groundwork_PolyT_chunks__bc5b8682856d
attribute [local fun_prop] P2M_Groundwork_PolyT_cond__4c673073da15
attribute [local fun_prop] P2M_Groundwork_PolyT_cons__3a60f43a3b86
attribute [local fun_prop] P2M_Groundwork_PolyT_find__e812ffd764ea
attribute [local fun_prop] P2M_Groundwork_PolyT_id__1c5d0f44cc8f
attribute [local fun_prop] P2M_Groundwork_PolyT_inl__78f4b62d65a1
attribute [local fun_prop] P2M_Groundwork_PolyT_inr__53ca1f30b2d3
attribute [local fun_prop] P2M_Groundwork_PolyT_ite__226169acf219
attribute [local fun_prop] P2M_Groundwork_PolyT_log2__935ea318e2e8
attribute [local fun_prop] P2M_Groundwork_PolyT_ofWord__0eb069943014
attribute [local fun_prop] P2M_Groundwork_PolyT_size__c8c8eb1b342f
attribute [local fun_prop] P2M_Groundwork_PolyT_some__e6a32bd6af45
attribute [local fun_prop] PaddedDescent.F.CertGrid.look_polyT
attribute [local fun_prop] PaddedDescent.F.CertGrid.nRect_polyT
attribute [local fun_prop] PaddedDescent.F.CertGrid.nRect_unary
attribute [local fun_prop] PaddedDescent.F.CertGrid.priceCol_polyT
attribute [local fun_prop] PaddedDescent.F.CertGrid.priceRow_polyT
attribute [local fun_prop] PaddedDescent.F.CertGrid.sideCtx_polyT
attribute [local fun_prop] PaddedDescent.F.CertNet.Pc2
attribute [local fun_prop] PaddedDescent.F.CertNet.UcU
attribute [local fun_prop] PaddedDescent.F.CertNet.betaC2
attribute [local fun_prop] PaddedDescent.F.CertNet.betaCU
attribute [local fun_prop] PaddedDescent.F.CertNet.capP
attribute [local fun_prop] PaddedDescent.F.CertNet.capU
attribute [local fun_prop] PaddedDescent.F.CertNet.col2
attribute [local fun_prop] PaddedDescent.F.CertNet.goodB2
attribute [local fun_prop] PaddedDescent.F.CertNet.isOne2
attribute [local fun_prop] PaddedDescent.F.CertNet.isPsi2
attribute [local fun_prop] PaddedDescent.F.CertNet.isW2
attribute [local fun_prop] PaddedDescent.F.CertNet.lAt2
attribute [local fun_prop] PaddedDescent.F.CertNet.labOf2
attribute [local fun_prop] PaddedDescent.F.CertNet.lbLen2
attribute [local fun_prop] PaddedDescent.F.CertNet.lbLens2
attribute [local fun_prop] PaddedDescent.F.CertNet.look_polyT
attribute [local fun_prop] PaddedDescent.F.CertNet.members2
attribute [local fun_prop] PaddedDescent.F.CertNet.nLab2
attribute [local fun_prop] PaddedDescent.F.CertNet.nP
attribute [local fun_prop] PaddedDescent.F.CertNet.nStates2
attribute [local fun_prop] PaddedDescent.F.CertNet.nU
attribute [local fun_prop] PaddedDescent.F.CertNet.prs2
attribute [local fun_prop] PaddedDescent.F.CertNet.qF2
attribute [local fun_prop] PaddedDescent.F.CertNet.qP12
attribute [local fun_prop] PaddedDescent.F.CertNet.qP22
attribute [local fun_prop] PaddedDescent.F.CertNet.qW2
attribute [local fun_prop] PaddedDescent.F.CertNet.rowSumU
attribute [local fun_prop] PaddedDescent.F.CertNet.stLenU
attribute [local fun_prop] PaddedDescent.F.CertNet.stLens2
attribute [local fun_prop] PaddedDescent.F.CertNet.validB2
attribute [local fun_prop] PaddedDescent.F.CertNet.zA2
attribute [local fun_prop] PaddedDescent.F.CertNet.zAt2
attribute [local fun_prop] PaddedDescent.F.CertNet.zOf2
attribute [local fun_prop] PaddedDescent.F.CertSide.botF2
attribute [local fun_prop] PaddedDescent.F.CertSide.c2P
attribute [local fun_prop] PaddedDescent.F.CertSide.c2U
attribute [local fun_prop] PaddedDescent.F.CertSide.cutF2
attribute [local fun_prop] PaddedDescent.F.CertSide.he2
attribute [local fun_prop] PaddedDescent.F.CertSide.itemF2
attribute [local fun_prop] PaddedDescent.F.CertSide.look2
attribute [local fun_prop] PaddedDescent.F.CertSide.node2
attribute [local fun_prop] PaddedDescent.F.CertSide.rectDig2
attribute [local fun_prop] PaddedDescent.F.CertSide.rectIx2
attribute [local fun_prop] PaddedDescent.F.CertSide.rectLen2
attribute [local fun_prop] PaddedDescent.F.CertSide.sideChk2
attribute [local fun_prop] PaddedDescent.F.CertSide.sideChunk2
attribute [local fun_prop] PaddedDescent.F.CertSide.sideEdges2
attribute [local fun_prop] PaddedDescent.F.CertSide.sideLabels2
attribute [local fun_prop] PaddedDescent.F.CertTop.betaOf_unary
attribute [local fun_prop] PaddedDescent.F.CertTop.capOf_unary
attribute [local fun_prop] PaddedDescent.F.CertTop.depthOf_unary
attribute [local fun_prop] PaddedDescent.F.CertTop.gU_polyT
attribute [local fun_prop] PaddedDescent.F.CertTop.layersOf_unary
attribute [local fun_prop] PaddedDescent.F.CertTop.mulU_polyT
attribute [local fun_prop] PaddedDescent.F.CertTop.polyT_pickKU
attribute [local fun_prop] PaddedDescent.F.CertTop.polyT_stepKU
attribute [local fun_prop] PaddedDescent.F.CertTop.polyT_theta
attribute [local fun_prop] PaddedDescent.F.CertTop.sOf_polyT
attribute [local fun_prop] PaddedDescent.F.CertTop.sOf_unary
attribute [local fun_prop] PaddedDescent.F.CertTop.sqU_polyT
attribute [local fun_prop] PaddedDescent.F.CertTop.tauOf_unary
attribute [local fun_prop] PaddedDescent.F.CertTop.two_pow_betaOf_unary
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.adm_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.clAt_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.cls_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.enc_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.linkB_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mW1_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mW2_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mW2l_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mW3_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mW4_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mW_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mWs_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mark_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mcap_unary
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mlab_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mu_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.mu_unary
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.ownB_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.qv_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.qv_unary
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.sign_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.str_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.tchB_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.tch_polyT
attribute [local fun_prop] PaddedDescent.F.Mark.Cert.tst_polyT
attribute [local fun_prop] PaddedDescent.F.cap_polyT
attribute [local fun_prop] WidthK.Prog.polyT_heartsP
attribute [local fun_prop] WidthK.Prog.polyT_maskP
attribute [local fun_prop] WidthK.Prog.polyT_pickK
attribute [local fun_prop] WidthK.Prog.polyT_stepK
attribute [local fun_prop] WidthK.Prog.polyT_tryT
attribute [local simp] GeneralPieces.Trim.length_bitsOf
attribute [local simp] GeneralPieces.Trim.length_rep
attribute [local simp] Groundwork.Host.upd_none
attribute [local simp] Groundwork.Host.withIO_none
attribute [local simp] Groundwork.Host.withIO_some
attribute [local simp] Groundwork.TM.beq_LR
attribute [local simp] Groundwork.TM.beq_RL
attribute [local simp] Groundwork.TM.beq_bL
attribute [local simp] Groundwork.TM.beq_bR
attribute [local simp] Groundwork.TM.length_mirror
attribute [local simp] Groundwork.TM.st4_cnt
attribute [local simp] Groundwork.TM.st4_src
attribute [local simp] Groundwork.TM.st4_t1
attribute [local simp] Groundwork.TM.st4_t2
attribute [local simp] Groundwork.TM.st_a
attribute [local simp] Groundwork.TM.st_b
attribute [local simp] Groundwork.TM.st_cnt
attribute [local simp] Groundwork.TM.st_main
attribute [local simp] Groundwork.TM.upd4_cnt
attribute [local simp] Groundwork.TM.upd4_src
attribute [local simp] Groundwork.TM.upd4_t1
attribute [local simp] Groundwork.TM.upd4_t2
attribute [local simp] Groundwork.TM.upd_a
attribute [local simp] Groundwork.TM.upd_b
attribute [local simp] Groundwork.TM.upd_main
attribute [local simp] Groundwork.TM.update_withIO
attribute [local simp] Groundwork.length_toWord
attribute [local simp] Groundwork.mem_words
attribute [local simp] Groundwork.size_bool
attribute [local simp] Groundwork.size_inl
attribute [local simp] Groundwork.size_inr
attribute [local simp] Groundwork.size_int
attribute [local simp] Groundwork.size_list
attribute [local simp] Groundwork.size_nat
attribute [local simp] Groundwork.size_none
attribute [local simp] Groundwork.size_prod
attribute [local simp] Groundwork.size_some
attribute [local simp] Groundwork.size_unit



set_option autoImplicit false
section
section
open RecursionWithPieces
open Groundwork PaddedDescent PaddedDescent.F CountKSat CountKSatRate ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.End Levels.Gen ClauseBound.TopN ClauseBound.TopN.Arith ClauseBound.ParityChecks ClauseBound.Both UniformInK VariableBound GeneralPieces
namespace RecursionWithPieces
theorem _root_.solution {R : ∀ (Idx : Type) [Enc Idx], Solver Idx → (U → U × Idx) → (U → U) → (ℕ → ℝ) → (ℕ → ℝ) → Prop} (hEnd : StEndS R) {P : PiecesF} {ρ : ℝ} {c x₀ : ℕ} (hρ : 1 / 2 ≤ ρ) (hρ1 : ρ < 1)
    (hP : Par P ρ c) (hm : P.m = 1) (hKeeps : P.Keeps) (hx : 18 ≤ x₀) (hc : c + 5 ≤ 2 ^ x₀) :
    R _ (solverOf P) (Pick.pick P x₀) (fun u => () :: u) (SatK.rN 1 (Real.logb 2 (1 / ρ))) (SatM.rPow (Real.logb 2 (1 / ρ))) := by
  obtain ⟨hp1, hp2, hp3, hp4⟩ := pick_spec P x₀
  obtain ⟨C₀, Q, hQ, hpick⟩ := seq_of_pick Chain.stChain2 stRate2 solveG2 Need.stNeedG P ρ c x₀ hρ hρ1 hP hm hx hc (Pick.pick P x₀) hp1 hp2 hp3 hp4
  have hA := PartA.thmRunningTime_a ρ x₀ hρ hρ1 hx
  obtain ⟨C, hC⟩ : ∃ C : ℕ, ρ ^ C ≤ 1 / 2 := by
    obtain ⟨C, hC⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hρ1
    exact ⟨C, hC.le⟩
  rw [← hpick]
  refine hEnd _ (solverOf P) (e ρ x₀) C₀ Q (solver_poly P hKeeps) (fun u => () :: u) (C + 1) (by fun_prop) (fun l => ?_) (fun l => ?_) _ _ (3 * (171 * (3 * x₀ + 6)))
    (fun n _ => MasterOL.le_rN (alpha_mem hρ hρ1).2 (by omega) n) (fun n hn => ?_) (fallBack_rN_of (alpha_mem hρ hρ1).2)
    (fun m _ => le_rPow (alpha_mem hρ hρ1).2 (by omega) m) (fun m _ => ?_) (rN_nonneg _) (rPow_nonneg _)
  · simpa using PartAUse.inv_two_pow_le_e hA hρ l
  · simpa using PartAUse.two_pow_le_div hA hρ hρ1 hC l
  · obtain ⟨hr1, hr2⟩ := root17_spec n
    have hK0 : (solverOf P).K (Q.idx 0) ≤ (root17 n).length := by
      by_contra h
      have h' := Nat.pow_le_pow_left (Nat.succ_le_of_lt (not_le.1 h)) 17
      exact absurd (h'.trans hn) (not_le.2 hr2)
    have hle := Q.pick_le _ hK0
    have hmax := Q.pick_max (root17 n)
    rw [Q.pick_idx, hQ, K_idx] at hle
    rw [hQ, K_idx] at hmax
    have h := PartAUse.e_mul_le (l := (Q.pick (root17 n)).1.length) (n := n) hρ hρ1 hx ((Nat.pow_le_pow_left hle 17).trans hr1)
      (hr2.trans_le (Nat.pow_le_pow_left (Nat.succ_le_of_lt hmax) 17))
    simpa [SatK.rN] using h
  · have hmax := Q.pick_max (root9 m)
    rw [hQ, K_idx] at hmax
    refine (PartAUse.e_le_rPow hρ hρ1 hx hmax).trans (mul_le_mul_of_nonneg_right ?_ (rPow_nonneg _ m))
    exact_mod_cast (by omega : 91 * (3 * x₀ + 6) ≤ 3 * (171 * (3 * x₀ + 6)))
end RecursionWithPieces
