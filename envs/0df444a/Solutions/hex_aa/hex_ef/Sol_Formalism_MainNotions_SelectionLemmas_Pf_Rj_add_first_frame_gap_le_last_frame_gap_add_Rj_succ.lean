-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.Rj_add_first_frame_gap_le_last_frame_gap_add_Rj_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:09:06.629061+00:00
-- url     : https://prove2.me/submissions/76c1b736-4c65-4c66-b2da-924498ee43a4

import Definitions.hex_f3.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumPosOfPer
import Definitions.hex_49.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_FrameZeroStrictMono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e9.hex_06.Thm_Formalism_MainNotions_SelectionLemmas_Pf_basics
import Theorems.hex_e0.hex_1c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_den_pos
import Theorems.hex_4c.hex_e3.Thm_Formalism_MainNotions_SelectionLemmas_Pf_lt_pow_Rj
import Theorems.hex_45.hex_c1.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_letters_bounds
import Theorems.hex_b2.hex_b3.Thm_Formalism_MainNotions_SelectionLemmas_Pf_pow_Rj_le
import Theorems.hex_3c.hex_8c.Thm_Formalism_MainNotions_SelectionLemmas_Pf_reflection_mem_Glev_castSucc
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (hX : X.Hyp p K) (j : ℤ) :
    (X.Rj p K j : ℤ) + (X.F.fr j 0 - X.F.fr (j - 1) 0) ≤
      X.F.fr (j + 1) (r - 1) - X.F.fr j (r - 1) + X.Rj p K (j + 1) := by
  have B := basics hX
  have h1 := pow_Rj_le hX j
  have h2 := lt_pow_Rj hX (j + 1)
  have d1 := den_pos hX j
  have d2 := den_pos hX (j + 1)
  unfold Tj at h1 h2
  rw [le_div_iff₀ d1] at h1
  rw [div_lt_iff₀ d2] at h2
  simp only [add_sub_cancel_right] at h2
  have hc0 : 0 < 8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) := by
    have h2 : (0 : ℝ) < X.Y := by linarith [B.Y1]
    have h3 : (0 : ℝ) < Dat.k (r := r) K := by linarith [B.k5]
    have h4 : (0 : ℝ) < X.Ns := by linarith [B.Ns1]
    positivity
  have h3 : (p : ℝ) ^ (X.Rj p K j + X.F.dist j (X.F.fr (j - 1) 0)) <
      (p : ℝ) ^ (X.Rj p K (j + 1) + 1 + X.F.dist (j + 1) (X.F.fr j 0)) := by
    rw [pow_add, pow_add _ (X.Rj p K (j + 1) + 1)]
    refine lt_of_mul_lt_mul_right ?_ hc0.le
    calc (p : ℝ) ^ X.Rj p K j * (p : ℝ) ^ X.F.dist j (X.F.fr (j - 1) 0) * (8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ))
        = (p : ℝ) ^ X.Rj p K j * (8 * X.Y * Dat.k (r := r) K ^ 2 * (X.Ns : ℝ) * (p : ℝ) ^ X.F.dist j (X.F.fr (j - 1) 0)) := by
          ring
      _ ≤ X.a := h1
      _ < _ := h2
      _ = _ := by ring
  have h4 := (pow_lt_pow_iff_right₀ B.p1).mp h3
  have b1 := mem_letters_bounds (reflection_mem_Glev_castSucc hX.valid j)
  have b2 := mem_letters_bounds (reflection_mem_Glev_castSucc hX.valid (j + 1))
  simp only [add_sub_cancel_right] at b2
  unfold Frames.dist at h4
  omega
end Formalism.MainNotions.SelectionLemmas.Pf
