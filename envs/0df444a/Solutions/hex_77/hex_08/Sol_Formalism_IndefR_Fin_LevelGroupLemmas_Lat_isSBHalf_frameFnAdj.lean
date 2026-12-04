-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.isSBHalf_frameFnAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:41:51.555185+00:00
-- url     : https://prove2.me/submissions/4c326b30-a369-4131-887b-f46e93137bab

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_7d.hex_60.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_gl_cancel_left
import Theorems.hex_64.hex_85.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_frMapAdj_eq
import Theorems.hex_be.hex_c6.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_isIntM_add
import Theorems.hex_e9.hex_ea.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_redM_of_int
import Theorems.hex_40.hex_a0.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_liftE_smul_mem
import Theorems.hex_23.hex_a4.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_sR_mem_intAf
import Theorems.hex_fa.hex_68.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_liftE_toEAf
import Theorems.hex_2c.hex_25.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_int_of_rf
import Theorems.hex_db.hex_83.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_liftEHom_single_smul
import Theorems.hex_56.hex_9d.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_toEAf_adjO_adj
import Theorems.hex_1e.hex_77.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_frMapAdj_add
import Theorems.hex_69.hex_51.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_frMapAdj_nsmul
import Theorems.hex_ea.hex_32.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_frMapAdj_latAll_int
import Theorems.hex_bc.hex_4c.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_infPart_cA_idemSum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
variable {S T ΛS ΛT}
set_option maxHeartbeats 4000000
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution (hPL : PlaceLatDual D) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1))
    (hS : IsSelfDualC S ΛS) (hT : IsSelfDualC T ΛT) {βS : GL (Fin S.rank) (EAf D)} {βT : GL (Fin T.rank) (EAf D)}
    (hfS : Formalism.L2.DIV.IsFrame βS ΛS) (hfT : Formalism.L2.DIV.IsFrame βT ΛT)
    {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {e : AE D} (he : IsIdemSum e P) (he2 : e * e = e)
    (G : (∀ PP : Formalism.L2.DIV.Pl D.host.E, Matrix (Fin S.rank) (Fin T.rank) (Formalism.L2.DIV.kP PP)) → ℂ)
    (hG : ∀ Y Y' : (∀ PP : Formalism.L2.DIV.Pl D.host.E, Matrix (Fin S.rank) (Fin T.rank) (Formalism.L2.DIV.kP PP)),
      (∀ PP ∈ P, Y PP = Y' PP) → G Y = G Y') :
    IsSBHalf (cA D e) (latAll S T ΛS ΛT) (frameFnAdj S T βS βT (cA D e) G) := by
  classical
  have he2' : cA D e * cA D e = cA D e := by rw [← map_mul, he2]
  obtain ⟨nA, hnA, hint⟩ := frMapAdj_latAll_int (ΛS := ΛS) hT hfS hfT
  obtain ⟨-, -, hP⟩ := hPL ψ hψ S T ΛS ΛT hS hT
  obtain ⟨-, -, -, hv⟩ := hP P e he
  have hpt : ∀ (i : Fin S.rank) (j : Fin T.rank), ∃ k : ℕ, 0 < k ∧
      k • (cA D e • ((GIE T * (((βS : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) * Matrix.single i j (1 : EAf D) *
        ((βT⁻¹ : GL (Fin T.rank) (EAf D)) : Matrix (Fin T.rank) (Fin T.rank) (EAf D))).map (sR D))ᵀ * GE S).map
          (liftE (D := D)))) ∈ latAll S T ΛS ΛT := by
    intro i j
    refine hv (cA D e) (Or.inr rfl) _ (fun a b => ?_)
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← mul_assoc, he2']
  choose kf hkf0 hkf using hpt
  have hk'0 : 0 < ∏ i, ∏ j, kf i j := Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hkf0 i j
  have hnP0 : 0 < ∏ PP ∈ P, Ideal.absNorm PP.asIdeal :=
    Finset.prod_pos fun PP _ => Nat.pos_of_ne_zero (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact PP.ne_bot)
  set k' := ∏ i, ∏ j, kf i j with hk'
  set nP := ∏ PP ∈ P, Ideal.absNorm PP.asIdeal with hnPdef
  have hnP : ∀ PP ∈ P, (((nP * k' : ℕ)) : 𝓞 D.host.E) ∈ PP.asIdeal := fun PP hPP => by
    rw [Nat.cast_mul]
    apply Ideal.mul_mem_right
    rw [hnPdef, ← Finset.mul_prod_erase P _ hPP, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.absNorm_mem _)
  refine ⟨fun t ht => ?_, nA * (nP * k'), Nat.mul_pos hnA (Nat.mul_pos hnP0 hk'0), fun u hu hue t => ?_, fun t ht => ?_⟩
  · by_contra hc
    exact ht (by unfold frameFnAdj; rw [if_neg (fun h => hc h.1)])
  · have hM : frMapAdj S T βS βT (t + (nA * (nP * k')) • u) =
        frMapAdj S T βS βT t + (nP * k') • (nA • frMapAdj S T βS βT u) := by
      rw [frMapAdj_add, frMapAdj_nsmul, mul_comm nA, mul_smul]
    have hK : IsIntM ((nP * k') • (nA • frMapAdj S T βS βT u)) := fun i j => nsmul_mem (hint u hu i j) _
    have hhe : ∀ i j, cA D e * (t + (nA * (nP * k')) • u) i j = cA D e * t i j + ((nA * (nP * k')) • u) i j := by
      intro i j
      simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, mul_smul_comm, hue i j]
    have hhalf : IsHalf (cA D e) (t + (nA * (nP * k')) • u) ↔ IsHalf (cA D e) t := by
      constructor
      · intro h i j
        have := h i j
        rw [hhe, Matrix.add_apply] at this
        exact add_right_cancel this
      · intro h i j
        rw [hhe, Matrix.add_apply, h i j]
    have hint' : IsIntM (frMapAdj S T βS βT t + (nP * k') • (nA • frMapAdj S T βS βT u)) ↔
        IsIntM (frMapAdj S T βS βT t) := by
      constructor
      · intro h i j
        have := sub_mem (h i j) (hK i j)
        rwa [Matrix.add_apply, add_sub_cancel_right] at this
      · intro h; exact isIntM_add h hK
    have hred : IsIntM (frMapAdj S T βS βT t) → ∀ PP ∈ P,
        redM PP (frMapAdj S T βS βT t + (nP * k') • (nA • frMapAdj S T βS βT u)) = redM PP (frMapAdj S T βS βT t) := by
      intro hN PP hPP
      ext i j
      rw [redM_of_int PP (isIntM_add hN hK), redM_of_int PP hN]
      have e1 : (⟨(frMapAdj S T βS βT t + (nP * k') • (nA • frMapAdj S T βS βT u)) i j, isIntM_add hN hK i j⟩ :
          ↥(Formalism.L2.Herm.intAf D.host.F D.host.E)) = ⟨frMapAdj S T βS βT t i j, hN i j⟩ +
          ⟨(nP * k') • (nA • frMapAdj S T βS βT u) i j, hK i j⟩ := Subtype.ext rfl
      rw [e1, map_add]
      have e2 : Formalism.L2.DIV.resS D.host.F PP ⟨(nP * k') • (nA • frMapAdj S T βS βT u) i j, hK i j⟩ = 0 :=
        int_of_rf PP (hint u hu i j) (nP * k') (hnP PP hPP)
      rw [e2, add_zero]
    unfold frameFnAdj
    rw [hM]
    by_cases hc : IsHalf (cA D e) t ∧ IsIntM (frMapAdj S T βS βT t)
    · rw [if_pos ⟨hhalf.2 hc.1, hint'.2 hc.2⟩, if_pos hc]
      exact hG _ _ (fun PP hPP => hred hc.2 PP hPP)
    · rw [if_neg (fun h => hc ⟨hhalf.1 h.1, hint'.1 h.2⟩), if_neg hc]
  · have hc : IsHalf (cA D e) t ∧ IsIntM (frMapAdj S T βS βT t) := by
      by_contra hc; exact ht (by unfold frameFnAdj; rw [if_neg hc])
    suffices hs : k' • t ∈ latAll S T ΛS ΛT by
      rw [show nA * (nP * k') = (nA * nP) * k' by ring, mul_smul]; exact nsmul_mem hs _
    have hinf : ∀ i j, infPart D (t i j) = 0 := fun i j => by
      rw [← hc.1 i j, map_mul, infPart_cA_idemSum he, zero_mul]
    have h1 : t = (t.map (toEAf D)).map (liftE (D := D)) := by ext a b; exact (liftE_toEAf _ (hinf a b)).symm
    have hA : (adjO S T t).map (toEAf D) = (βS : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) * frMapAdj S T βS βT t *
        ((βT⁻¹ : GL (Fin T.rank) (EAf D)) : Matrix (Fin T.rank) (Fin T.rank) (EAf D)) := by
      rw [frMapAdj_eq]
      simp only [Matrix.mul_assoc, gl_cancel_left, Units.mul_inv, Matrix.mul_one]
    have hsg : ∀ (M : Matrix (Fin S.rank) (Fin T.rank) (EAf D)),
        GIE T * (((βS : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) * M *
          ((βT⁻¹ : GL (Fin T.rank) (EAf D)) : Matrix (Fin T.rank) (Fin T.rank) (EAf D))).map (sR D))ᵀ * GE S =
        ∑ i, ∑ j, sR D (M i j) • (GIE T * (((βS : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) *
          Matrix.single i j (1 : EAf D) *
          ((βT⁻¹ : GL (Fin T.rank) (EAf D)) : Matrix (Fin T.rank) (Fin T.rank) (EAf D))).map (sR D))ᵀ * GE S) := by
      intro M
      have hs : ∀ i j, Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : EAf D) := fun i j => by
        rw [Matrix.smul_single, smul_eq_mul, mul_one]
      conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      simp only [hs, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [show ((∑ i, ∑ j, M i j • ((βS : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) * Matrix.single i j (1 : EAf D) *
          ((βT⁻¹ : GL (Fin T.rank) (EAf D)) : Matrix (Fin T.rank) (Fin T.rank) (EAf D)))).map (sR D)) =
          (sR D).toAddMonoidHom.mapMatrix (∑ i, ∑ j, M i j • ((βS : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) *
            Matrix.single i j (1 : EAf D) *
            ((βT⁻¹ : GL (Fin T.rank) (EAf D)) : Matrix (Fin T.rank) (Fin T.rank) (EAf D)))) from rfl]
      simp only [map_sum, Matrix.transpose_sum, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [show (sR D).toAddMonoidHom.mapMatrix (M i j • ((βS : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) *
          Matrix.single i j (1 : EAf D) *
          ((βT⁻¹ : GL (Fin T.rank) (EAf D)) : Matrix (Fin T.rank) (Fin T.rank) (EAf D)))) =
          sR D (M i j) • ((βS : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) * Matrix.single i j (1 : EAf D) *
          ((βT⁻¹ : GL (Fin T.rank) (EAf D)) : Matrix (Fin T.rank) (Fin T.rank) (EAf D))).map (sR D) by
        ext a b; simp only [AddMonoidHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
          RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe]]
      rw [Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul]
    have hdec : t = ∑ i, ∑ j, liftE (sR D (frMapAdj S T βS βT t i j)) •
        (cA D e • ((GIE T * (((βS : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) * Matrix.single i j (1 : EAf D) *
          ((βT⁻¹ : GL (Fin T.rank) (EAf D)) : Matrix (Fin T.rank) (Fin T.rank) (EAf D))).map (sR D))ᵀ * GE S).map
            (liftE (D := D)))) := by
      have h3 : t = cA D e • t := by ext a b; simp only [Matrix.smul_apply, smul_eq_mul, hc.1 a b]
      conv_lhs => rw [h3, h1, toEAf_adjO_adj, hA, hsg]
      rw [show (∑ i, ∑ j, sR D (frMapAdj S T βS βT t i j) • (GIE T * (((βS : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) *
          Matrix.single i j (1 : EAf D) *
          ((βT⁻¹ : GL (Fin T.rank) (EAf D)) : Matrix (Fin T.rank) (Fin T.rank) (EAf D))).map (sR D))ᵀ * GE S)).map
            (liftE (D := D)) =
        (liftEHom D).mapMatrix (∑ i, ∑ j, sR D (frMapAdj S T βS βT t i j) • (GIE T *
          (((βS : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) * Matrix.single i j (1 : EAf D) *
          ((βT⁻¹ : GL (Fin T.rank) (EAf D)) : Matrix (Fin T.rank) (Fin T.rank) (EAf D))).map (sR D))ᵀ * GE S)) from rfl]
      simp only [map_sum, liftEHom_single_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => smul_comm _ _ _
    rw [hdec, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_comm]
    refine liftE_smul_mem (sR_mem_intAf (hc.2 i j)) _ ?_
    obtain ⟨m, hm⟩ : kf i j ∣ k' :=
      dvd_trans (Finset.dvd_prod_of_mem (fun j => kf i j) (Finset.mem_univ j))
        (Finset.dvd_prod_of_mem (fun i => ∏ j, kf i j) (Finset.mem_univ i))
    rw [hm, mul_comm, mul_smul]
    exact nsmul_mem (hkf i j) m
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
