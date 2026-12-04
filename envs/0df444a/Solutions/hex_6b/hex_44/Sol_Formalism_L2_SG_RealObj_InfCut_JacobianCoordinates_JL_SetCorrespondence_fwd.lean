-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence.fwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:20:06.180848+00:00
-- url     : https://prove2.me/submissions/e4d69c16-9464-4e7b-ab4f-16f891154b78

import Mathlib
import Definitions.hex_b6.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacExGoodOfN
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_ba.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MulVecMapMem
import Theorems.hex_bf.hex_08.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_mem_supSub
import Theorems.hex_ce.hex_a1.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_colEntry
import Theorems.hex_f7.hex_e1.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_fixX
import Theorems.hex_d1.hex_78.Thm_P2M_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_Hpk_apply__8583c2c7eabb
import Theorems.hex_47.hex_9d.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_HpkMul
import Theorems.hex_b3.hex_4f.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_HpkZero
import Theorems.hex_40.hex_94.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_ring_key
import Theorems.hex_44.hex_fe.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_hW_eq
import Theorems.hex_81.hex_7a.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_diag_ct
import Theorems.hex_46.hex_65.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_dW_star
import Theorems.hex_21.hex_24.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_SetCorrespondence_dS_star
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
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
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5c.hex_99.Thm_Formalism_QuantumDeterminants_GBasic_Hpk_sq
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL
open Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
variable {k r : ℕ}
namespace Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
theorem _root_.solution (g : Mk k r) (zH : Vk k r) (hg : gᴴ * Formalism.QuantumDeterminants.Hpk k r * g = Formalism.QuantumDeterminants.Hpk k r)
    (hz : Formalism.QuantumDeterminants.inWb k r zH) (hI : InSstd g zH) : g ∈ Formalism.QuantumDeterminants.Sset k r zH := by
  have G1 : ∀ (a : Fin r) (i : Fin (2 * r + k + 1)), a.val ≤ i.val →
      g i (Formalism.QuantumDeterminants.eI k r a) = if i.val = a.val then 1 else 0 := by
    intro a i hi
    have := mem_supSub.1 (hI.1 a) i hi
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, stdX, colEntry, sub_eq_zero] at this
    rw [this, Formalism.QuantumDeterminants.bvec, Pi.single_apply]
    by_cases h : i.val = a.val
    · rw [if_pos (Fin.ext h), if_pos h]
    · rw [if_neg (fun e => h (congrArg Fin.val e)), if_neg h]
  have G2 : ∀ i : Fin (2 * r + k + 1), r ≤ i.val → (g *ᵥ zH) i = zH i := by
    intro i hi
    have := mem_supSub.1 hI.2 i hi
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, sub_eq_zero] at this
  have G3 : ∀ (a : ℕ) (ha : a < r) (j : Fin (2 * r + k + 1)), j.val ≤ r + k →
      g ⟨2 * r + k - a, by omega⟩ j = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a IH =>
      intro ha j hj
      have hh := congrFun (congrFun hg (Formalism.QuantumDeterminants.eI k r ⟨a, ha⟩)) j
      rw [HpkZero (Formalism.QuantumDeterminants.eI k r ⟨a, ha⟩) ha j hj, Matrix.mul_assoc, Matrix.mul_apply,
        Finset.sum_eq_single (Formalism.QuantumDeterminants.eI k r ⟨a, ha⟩)] at hh
      · rw [Matrix.conjTranspose_apply, G1 ⟨a, ha⟩ (Formalism.QuantumDeterminants.eI k r ⟨a, ha⟩) le_rfl,
          if_pos (show (Formalism.QuantumDeterminants.eI k r ⟨a, ha⟩).val = (⟨a, ha⟩ : Fin r).val from rfl), star_one, one_mul,
          HpkMul g _ ha j] at hh
        exact hh
      · intro p _ hp
        have hpv : p.val ≠ a := fun h => hp (Fin.ext h)
        rw [Matrix.conjTranspose_apply]
        by_cases hpa : a ≤ p.val
        · rw [G1 ⟨a, ha⟩ p hpa, if_neg (show ¬ p.val = (⟨a, ha⟩ : Fin r).val from hpv), star_zero, zero_mul]
        · rw [HpkMul g p (by omega) j, IH p.val (by omega) (by omega) j hj, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  have G3' : ∀ i j : Fin (2 * r + k + 1), r + k < i.val → j.val ≤ r + k → g i j = 0 := by
    intro i j hi hj
    have e : i = ⟨2 * r + k - (2 * r + k - i.val), by omega⟩ :=
      Fin.ext (by have := i.isLt; show i.val = 2 * r + k - (2 * r + k - i.val); omega)
    rw [e]; exact G3 _ (by have := i.isLt; omega) j hj
  have hDD : diagonal (dW k r) * diagonal (dW k r) = diagonal (dW k r) := by
    rw [diagonal_mul_diagonal]; congr 1; funext i; unfold dW; split_ifs <;> simp
  have hDH : diagonal (dW k r) * Formalism.QuantumDeterminants.Hpk k r = Formalism.QuantumDeterminants.Hpk k r * diagonal (dW k r) := by
    ext i j
    rw [diagonal_mul, mul_diagonal, Hpk_apply']
    unfold dW
    split_ifs <;> first | (exfalso; omega) | simp
  have hH1 : Formalism.QuantumDeterminants.Hpk k r * (1 - diagonal (dW k r)) =
      diagonal (dS k r) * Formalism.QuantumDeterminants.Hpk k r + Formalism.QuantumDeterminants.Hpk k r * diagonal (dS k r) := by
    ext i j
    rw [mul_sub, mul_one, Matrix.sub_apply, Matrix.add_apply, mul_diagonal, diagonal_mul, mul_diagonal,
      Hpk_apply']
    unfold dW dS
    split_ifs <;> first | (exfalso; omega) | simp
  have hSg : diagonal (dS k r) * g * diagonal (dW k r) = 0 := by
    ext i j
    rw [mul_diagonal, diagonal_mul, Matrix.zero_apply]
    unfold dS dW
    split_ifs with h1 h2
    · rw [G3' i j h1 h2.2]; simp
    all_goals simp
  have hgS : diagonal (dW k r) * gᴴ * diagonal (dS k r) = 0 := by
    have := congrArg conjTranspose hSg
    rw [conjTranspose_mul, conjTranspose_mul, diag_ct _ dW_star, diag_ct _ dS_star, conjTranspose_zero,
      ← mul_assoc] at this
    exact this
  have hU : (hW g)ᴴ * Formalism.QuantumDeterminants.Hpk k r * hW g = Formalism.QuantumDeterminants.Hpk k r := by
    rw [hW_eq, conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_sub, conjTranspose_one,
      diag_ct _ dW_star, ← mul_assoc]
    exact ring_key _ _ _ _ _ hDD hDH hg hH1 hSg hgS
  have hX : ∀ b : Fin r, hW g *ᵥ stdX k r b = stdX k r b := by
    intro b; ext i
    rw [stdX, colEntry]
    simp only [hW, Matrix.of_apply]
    rw [if_neg (fun h => absurd h.2.1 (by show ¬ r ≤ b.val; have := b.isLt; omega)), Formalism.QuantumDeterminants.bvec,
      Pi.single_apply]
  have hSx : ∀ b : Fin r, hW g *ᵥ Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.esI k r b) = Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.esI k r b) := by
    intro b; ext i
    rw [colEntry]
    simp only [hW, Matrix.of_apply]
    rw [if_neg (fun h => absurd h.2.2 (by show ¬ 2 * r + k - b.val ≤ r + k; have := b.isLt; omega)),
      Formalism.QuantumDeterminants.bvec, Pi.single_apply]
  have hZ : hW g *ᵥ zH = zH := by
    ext i
    by_cases hi : r ≤ i.val ∧ i.val ≤ r + k
    · have G := G2 i hi.1
      simp only [Matrix.mulVec, dotProduct] at G ⊢
      rw [← G]
      apply Finset.sum_congr rfl
      intro j _
      simp only [hW, Matrix.of_apply]
      by_cases hj : r ≤ j.val ∧ j.val ≤ r + k
      · rw [if_pos ⟨hi, hj⟩]
      · rw [if_neg (fun h => hj h.2), hz j (by omega), mul_zero, mul_zero]
    · simp [Matrix.mulVec, dotProduct, hW, hi]
  obtain ⟨hinv, hinvDef⟩ : ∃ M : Mk k r, M = Formalism.QuantumDeterminants.Hpk k r * (hW g)ᴴ * Formalism.QuantumDeterminants.Hpk k r := ⟨_, rfl⟩
  have hih : hinv * hW g = 1 := by
    calc hinv * hW g = Formalism.QuantumDeterminants.Hpk k r * ((hW g)ᴴ * Formalism.QuantumDeterminants.Hpk k r * hW g) := by
          rw [hinvDef]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hU, Formalism.QuantumDeterminants.GBasic.Hpk_sq]
  have hhi : hW g * hinv = 1 := mul_eq_one_comm.1 hih
  have hinvX : ∀ v ∈ supSub k r r, hinv *ᵥ v = v := by
    refine fixX hinv (fun b => ?_)
    conv_lhs => rw [← hX b]
    rw [Matrix.mulVec_mulVec, hih, Matrix.one_mulVec]
  have hinvU : hinvᴴ * Formalism.QuantumDeterminants.Hpk k r * hinv = Formalism.QuantumDeterminants.Hpk k r := by
    calc hinvᴴ * Formalism.QuantumDeterminants.Hpk k r * hinv = hinvᴴ * ((hW g)ᴴ * Formalism.QuantumDeterminants.Hpk k r * hW g) * hinv := by rw [hU]
      _ = (hW g * hinv)ᴴ * Formalism.QuantumDeterminants.Hpk k r * (hW g * hinv) := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Formalism.QuantumDeterminants.Hpk k r := by rw [hhi, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  have hmU : (hinv * g)ᴴ * Formalism.QuantumDeterminants.Hpk k r * (hinv * g) = Formalism.QuantumDeterminants.Hpk k r := by
    calc (hinv * g)ᴴ * Formalism.QuantumDeterminants.Hpk k r * (hinv * g) = gᴴ * (hinvᴴ * Formalism.QuantumDeterminants.Hpk k r * hinv) * g := by
          rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Formalism.QuantumDeterminants.Hpk k r := by rw [hinvU, hg]
  refine ⟨hW g, ⟨hU, fun a => ⟨hX a, hSx a⟩, hZ⟩, hinv * g, ⟨hmU, ?_, ?_⟩, ?_⟩
  · intro a i hai
    have hg1 : g *ᵥ stdX k r a ∈ supSub k r r := by
      rw [mem_supSub]; intro i' hi'
      rw [stdX, colEntry, G1 a i' (by have := a.isLt; omega), if_neg (by have := a.isLt; omega)]
    have := congrFun (show (hinv * g) *ᵥ stdX k r a = g *ᵥ stdX k r a by
      rw [← Matrix.mulVec_mulVec]; exact hinvX _ hg1) i
    rw [stdX, colEntry, colEntry] at this
    rw [this, G1 a i hai]
    by_cases hia : i.val = a.val
    · rw [if_pos hia, if_pos (Fin.ext hia)]
    · rw [if_neg hia, if_neg (fun h => hia (congrArg Fin.val h))]
  · intro i j hj1 hj2 hi
    have hx : g *ᵥ Formalism.QuantumDeterminants.bvec j - hW g *ᵥ Formalism.QuantumDeterminants.bvec j ∈ supSub k r r := by
      rw [mem_supSub]; intro i' hi'
      rw [Pi.sub_apply, colEntry, colEntry]
      simp only [hW, Matrix.of_apply]
      by_cases hw : r ≤ i'.val ∧ i'.val ≤ r + k
      · rw [if_pos ⟨hw, hj1, hj2⟩, sub_self]
      · rw [if_neg (fun h => hw h.1), if_neg (fun h => hw (by rw [h]; exact ⟨hj1, hj2⟩)), sub_zero,
          G3' i' j (by omega) hj2]
    have hm : (hinv * g) *ᵥ Formalism.QuantumDeterminants.bvec j =
        Formalism.QuantumDeterminants.bvec j + (g *ᵥ Formalism.QuantumDeterminants.bvec j - hW g *ᵥ Formalism.QuantumDeterminants.bvec j) := by
      have e : g *ᵥ Formalism.QuantumDeterminants.bvec j =
          hW g *ᵥ Formalism.QuantumDeterminants.bvec j + (g *ᵥ Formalism.QuantumDeterminants.bvec j - hW g *ᵥ Formalism.QuantumDeterminants.bvec j) := by abel
      rw [← Matrix.mulVec_mulVec]
      conv_lhs => rw [e]
      rw [Matrix.mulVec_add, hinvX _ hx, Matrix.mulVec_mulVec, hih, Matrix.one_mulVec]
    have := congrFun hm i
    rw [colEntry, Pi.add_apply, mem_supSub.1 hx i hi, add_zero, Formalism.QuantumDeterminants.bvec, Pi.single_apply] at this
    exact this
  · rw [← Matrix.mul_assoc, hhi, Matrix.one_mul]
end Formalism.L2.SG.RealObj.InfCut.JacobianCoordinates.JL.SetCorrespondence
