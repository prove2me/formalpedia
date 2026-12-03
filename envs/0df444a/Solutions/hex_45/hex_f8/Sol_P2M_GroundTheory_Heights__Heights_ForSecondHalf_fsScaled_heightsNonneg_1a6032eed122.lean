-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_heightsNonneg_1a6032eed122
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T01:24:58.911512+00:00
-- url     : https://prove2.me/submissions/5cb18b3e-52a7-4364-b4ed-15de703a43e8

import Mathlib
import Definitions.hex_15.hex_8f.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallCountBound
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
import Definitions.hex_63.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PScaledFSTopPos
import Definitions.hex_3d.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPerturbSemipos
import Definitions.hex_a6.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ZcombIsConjInvariantH
import Definitions.hex_94.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SmallSectionCountLeOfInjOn
import Definitions.hex_7f.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefOnGenericOfSemipos
import Definitions.hex_a6.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PSmallGenHeightsNonneg
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_52.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PFSSmallCountBound
import Theorems.hex_f5.hex_60.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_semipos_ad9b177cb184
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_af.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbChart_proof_b67838553dfb
import Theorems.hex_b1.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbEq_proof_db68670721ab
import Theorems.hex_5a.hex_52.Thm_P2M_GroundTheory_Heights__Heights_FSInv_AmbUnitary_proof_8be33862c49f
import Theorems.hex_e0.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_FSInv_ChartIndep_proof_729208691835
import Theorems.hex_a6.hex_10.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Definite_proof_2714b0b78746
import Theorems.hex_31.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_FSInv_FormIntegral_proof_3d1e0087f289
import Theorems.hex_e1.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FSInv_InnerSelf_proof_450b3575adbd
import Theorems.hex_09.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_FSInv_LinChange_proof_367ed48aece5
import Theorems.hex_33.hex_25.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Orth_proof_6e24825ca27c
import Theorems.hex_c9.hex_57.Thm_P2M_GroundTheory_Heights__Heights_FSInv_PairMk_proof_6fa8d3591794
import Theorems.hex_33.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Parseval_proof_7870fd4f335f
import Theorems.hex_2a.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Radial_proof_ff182e738d32
import Theorems.hex_cc.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_FSInv_Sesq_proof_5b1dd4e5fcc4
import Theorems.hex_c7.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_FSInv_UnitaryInv_proof_06b1ae541b9d
import Theorems.hex_2f.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_a_47d0e9a3573d
import Theorems.hex_1a.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_fsScaled_h_86da084f10d0
import Theorems.hex_b9.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FsLineLevi_proof_536c23856f50
import Theorems.hex_e3.hex_80.Thm_P2M_GroundTheory_Heights__Heights_FsLineSmooth_proof_04d97fb10246
import Theorems.hex_87.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G2_proof_817990bc0a7e
import Theorems.hex_cb.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G3_proof_d32982fffe6d
import Theorems.hex_ba.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_proof_778fdb38237b
import Theorems.hex_6b.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_IntegralAgainstPositive_proof_1903558b4356
import Theorems.hex_01.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefOnGenericOfSemipos_proof_a7229eba716d
import Theorems.hex_28.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PerturbSemipos_proof_97a0ed3a5d4c
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_15.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSTopPos_logNorm_fsH_nonpos_4b6374eccd1c
import Theorems.hex_c0.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ScaledFSTopPos_proof_bdc3869f3594
import Theorems.hex_a8.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallGenHeightsNonneg_proof_b39544790e18
import Theorems.hex_f3.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIUnique_coordMonomial_not_mem_f731ea15fea9
import Theorems.hex_d6.hex_34.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIUnique_isMultiHomog_coordMonomial_563e18c6b1cf
import Theorems.hex_f3.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Inter_ThmIUnique_proof_f17f8e3746d5
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I2 GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
  Filter Topology
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
theorem _root_.solution (P : Ideal (MRing ι)) {C : ℝ} (hC : 1 ≤ C) (II : IntersectionSystem)
    (hII : IsIntersectionSystem II) : HeightsNonneg II P (fsScaled ι C) := by
  classical
  have hC0 : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hBa := fsScaled_a ι C
  let e := Fintype.equivFin (∀ k, ι k)
  let w : Fin (Fintype.card (∀ k, ι k)) → MRing ι :=
    fun j => ∏ k, (X ⟨k, e.symm j k⟩ : MRing ι) ^ (fun _ : K => (1 : ℕ)) k
  refine SmallGenHeightsNonneg.proof K ι P (fsScaled ι C) II _ w hII (fsScaled_semipos P C).1
    (fun k => by rw [hBa]; norm_num) (fun j => ?_) (fun Q hQ _ => ?_) (fun j z hz => ?_)
  · have h := GroundTheory.Heights₂.Heights.Inter.ThmIUnique.isMultiHomog_coordMonomial (e.symm j) (fun _ : K => (1 : ℕ))
    convert h using 1
    funext k
    rw [hBa]
    rfl
  · let c : ∀ k, ι k := fun k => (hQ.2.2 k).choose
    exact ⟨e c, by
      simp only [w, Equiv.symm_apply_apply]
      exact GroundTheory.Heights₂.Heights.Inter.ThmIUnique.coordMonomial_not_mem hQ.1 c
        (fun k => (hQ.2.2 k).choose_spec) _⟩
  · have hpos := (fsH ι).pos z hz.1
    have hlog := ScaledFSTopPos.logNorm_fsH_nonpos (e.symm j) hz.1
    unfold logNorm at hlog
    rw [Real.log_nonpos_iff (div_nonneg (norm_nonneg _) hpos.le), div_le_one hpos] at hlog
    rw [fsScaled_h ι hC0]
    exact hlog.trans (le_mul_of_one_le_left hpos.le hC)
end GroundTheory.Heights₂.Heights.ForSecondHalf
