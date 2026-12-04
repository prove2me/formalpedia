-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage.trivAmb_hyps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:39:16.94872+00:00
-- url     : https://prove2.me/submissions/a7a4d75f-93b6-4aef-9fdf-810e417bf051

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Theorems.hex_c8.hex_1f.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_trivAmb_partLat
import Theorems.hex_4f.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_trivAmb_img
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace Formalism.L2.GlobalTheoryTheory.DivPassage
theorem _root_.solution (S : IndefData Df) (N : IndefNum Bs) (hX : ∀ v, IsUnit (S.XE v).det)
    (hL : Submodule.IsLattice K S.RR) (hne : S.RR ≠ ⊥) (hla : 0 ≤ N.la) (hde : 0 ≤ N.de) :
    (trivAmb S).FramesG ∧ (trivAmb S).LatG ∧
    (trivAmb S).EmbAt (trivAmb S).ι0 (trivAmb S).ep0 (trivAmb S).h0 S.XE ∧
    (trivAmb S).EmbAt (trivAmb S).ι1 (trivAmb S).ep1 (trivAmb S).h1 S.XE ∧
    (trivAmb S).SandAt (trivAmb S).ι0 (trivAmb S).ep0 (trivAmb S).h0 S.RR ∧
    (trivAmb S).SandAt (trivAmb S).ι1 (trivAmb S).ep1 (trivAmb S).h1 S.RR ∧
    (trivAmb S).Sizes N.la ∧ (trivAmb S).Ranks ∧ (trivAmb S).Deg0 ∧ (trivAmb S).Deg1 ∧ (trivAmb S).MaxT ∧
    (trivAmb S).Mult N.de ∧ (trivAmb S).RowsG := by
  letI : Unique (trivAmb S).S := inferInstanceAs (Unique Unit)
  have hP1 : (trivAmb S).partLat (trivAmb S).ep0 = S.RR := trivAmb_partLat S
  have hRP0 : (trivAmb S).latticeAtBaseLevel = S.RR := hP1
  have hRP1 : (trivAmb S).latticeAtSharpLevel = S.RR := hP1
  have hRs : ∀ s, (trivAmb S).Rs s = S.RR := by
    intro s
    have : (trivAmb S).ep0 * (trivAmb S).es s = (trivAmb S).ep0 := by
      exact mul_one _
    unfold LevelAmb.Rs; rw [this]; exact hP1
  have hsc : Formalism.BranchingDeterminantCap.scaleFrame (Real.sqrt (((trivAmb S).h0 : ℕ) : ℝ)) (trivAmb S).Xg = S.XE := by
    funext v
    show ((Real.sqrt ((1 : ℕ) : ℝ) : ℝ) : ℂ) • S.XE v = S.XE v
    rw [Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_smul]
  have hemb : (trivAmb S).EmbAt (trivAmb S).ι0 (trivAmb S).ep0 (trivAmb S).h0 S.XE := by
    refine ⟨fun x y h => ?_, rfl, fun v x y => ?_⟩
    · change (1 : Matrix (Fin S.D) (Fin S.D) K) *ᵥ x = (1 : Matrix (Fin S.D) (Fin S.D) K) *ᵥ y at h
      rwa [Matrix.one_mulVec, Matrix.one_mulVec] at h
    · rw [hsc]
      show _ = Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K (Fin S.D)) S.XE v ((1 : Matrix (Fin S.D) (Fin S.D) K) *ᵥ x)
        ((1 : Matrix (Fin S.D) (Fin S.D) K) *ᵥ y)
      rw [Matrix.one_mulVec, Matrix.one_mulVec]
  have hsand : (trivAmb S).SandAt (trivAmb S).ι0 (trivAmb S).ep0 (trivAmb S).h0 S.RR := by
    refine ⟨?_, fun y hy => ?_⟩
    · rw [trivAmb_img, hP1]
      exact le_rfl
    · rw [trivAmb_img]; rw [hP1] at hy
      show ((1 : ℕ) : 𝓞 K) • y ∈ S.RR
      rwa [Nat.cast_one, one_smul]
  have hG : Real.log ((trivAmb S).G : ℝ) = 0 := by
    show Real.log ((1 : ℕ) : ℝ) = 0
    rw [Nat.cast_one, Real.log_one]
  refine ⟨hX, hL, hemb, hemb, hsand, hsand, ⟨one_pos, le_rfl, one_pos, le_rfl, by rw [hG]; exact hla⟩,
    ⟨?_, ?_⟩, ?_, ?_, ?_, ⟨one_pos, fun _ => ⟨?_, ?_⟩⟩, ⟨?_, ?_⟩⟩
  · rw [hRP0, Fintype.sum_unique, hRs]
  · rw [hRP1, Fintype.sum_unique, hRs]
    show Formalism.HN.rkK S.RR = 1 * Formalism.HN.rkK S.RR
    rw [one_mul]
  · unfold LevelAmb.Deg0; rw [hRP0, Fintype.sum_unique, hRs, hG]; simp
  · unfold LevelAmb.Deg1; rw [hRP1, Fintype.sum_unique, hRs, hG]
    show ((1 : ℕ) : ℝ) * _ - _ ≤ _
    simp
  · unfold LevelAmb.MaxT; rw [hRP0, hRP1, hG]; simp
  · show (1 - N.de) * (1 : ℝ) ≤ ((1 : ℕ) : ℝ)
    push_cast; linarith
  · show ((1 : ℕ) : ℝ) ≤ (1 + N.de) * (1 : ℝ)
    push_cast; linarith
  · rw [hRP0]; exact hne
  · rw [hRP1]; exact hne
end Formalism.L2.GlobalTheoryTheory.DivPassage
