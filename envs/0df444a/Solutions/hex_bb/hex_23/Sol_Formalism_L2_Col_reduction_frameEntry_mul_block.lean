-- Prove2me | solution 1 for Formalism.L2.Col.reduction_frameEntry_mul_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T02:13:24.513614+00:00
-- url     : https://prove2.me/submissions/8387f838-fbe2-44cb-808b-3fac1667254b

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_0e.hex_e4.Thm_Formalism_L2_Col_frameIndex_framePos
import Theorems.hex_54.hex_96.Thm_Formalism_L2_Col_framePos_lt
import Theorems.hex_e5.hex_f5.Thm_Formalism_L2_Col_reducedMatrix_mul
import Theorems.hex_bd.hex_05.Thm_Formalism_L2_Col_reduction_frameEntry_eq_matrix
import Theorems.hex_71.hex_fc.Thm_Formalism_L2_Col_symIndex_lt_iff
import Theorems.hex_98.hex_b8.Thm_Formalism_L2_Col_reducedMatrix_parahoric_blockTriangular
import Theorems.hex_f2.hex_1b.Thm_Formalism_L2_Col_ob2Beta_blk
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_af.hex_6f.Thm_Formalism_L2_Col_symFIdx_lt
import Theorems.hex_b2.hex_8e.Thm_Formalism_L2_Col_symFPos_fIdx
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3b.hex_41.Thm_Formalism_L2_Ker_Cong1_symm
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_dc.hex_65.Thm_Formalism_L2_Th1_H_IsQuadFn0_symm
import Theorems.hex_07.hex_ef.Thm_Formalism_L2_Th1_H_IsQuadFn_symm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t j n c : ℕ}
    (hk : k₀ ≤ n) (hr : k₀ + rS < r) (hrN : r + j * t ≤ n + c) (ht : 0 < t) {κ κ' : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hκ : κ ∈ LocE.JGsym P q k₀ rS r t n c) (hκ' : κ' ∈ LocE.JGsym P q k₀ rS r t n c) {i : ℕ} (hi : i < j) (s s' : Fin t) :
    redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) (κ * κ').toLinearMap (r + i * t + s.1) (r + i * t + s'.1)) =
      ∑ u : Fin t, redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) κ.toLinearMap (r + i * t + s.1) (r + i * t + u.1)) *
        redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) κ'.toLinearMap (r + i * t + u.1) (r + i * t + s'.1)) := by
  have hq0 := ciQ_ne_zero hu
  have hjt : (i + 1) * t ≤ j * t := Nat.mul_le_mul_right t hi
  have hbd : ∀ u : Fin t, r + i * t + u.1 < n + c := by
    intro u
    have := u.2
    rw [Nat.succ_mul] at hjt
    omega
  obtain ⟨g, hg⟩ : ∃ g : Fin t → Fin (n + c), ∀ u, g u = ⟨LocE.fIdx k₀ c n (r + i * t + u.1), symFIdx_lt hk (hbd u)⟩ :=
    ⟨_, fun _ => rfl⟩
  have hR : ∀ u : Fin t,
      redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) κ.toLinearMap (r + i * t + s.1) (r + i * t + u.1)) *
        redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) κ'.toLinearMap (r + i * t + u.1) (r + i * t + s'.1)) =
      ob2M P q κ (g s) (g u) * ob2M P q κ' (g u) (g s') := fun u => by
    simp only [hg]
    rw [reduction_frameEntry_eq_matrix hk (hbd s) (hbd u), reduction_frameEntry_eq_matrix hk (hbd u) (hbd s')]
  have hL : redP P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) (κ * κ').toLinearMap (r + i * t + s.1) (r + i * t + s'.1)) =
      ∑ x : Fin (n + c), ob2M P q κ (g s) x * ob2M P q κ' x (g s') := by
    simp only [hg]
    rw [reduction_frameEntry_eq_matrix hk (hbd s) (hbd s'), reducedMatrix_mul hq0 hκ.1 hκ'.1, Matrix.mul_apply]
  rw [hL, Finset.sum_congr rfl fun u _ => hR u]
  have hgp : ∀ u, LocE.fPos k₀ c n (g u).1 = r + i * t + u.1 := fun u => by rw [hg]; exact symFPos_fIdx hk (hbd u)
  have hginj : Function.Injective g := by
    intro u u' h
    have h1 := hgp u
    rw [h, hgp u'] at h1
    exact Fin.ext (by omega)
  refine Eq.trans ?_ (Finset.sum_image (f := fun x => ob2M P q κ (g s) x * ob2M P q κ' x (g s')) (s := Finset.univ)
    fun u _ u' _ h => hginj h)
  refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_).symm
  have hBk := reducedMatrix_parahoric_blockTriangular hq hu hk hr hκ
  have hBk' := reducedMatrix_parahoric_blockTriangular hq hu hk hr hκ'
  have hbs : betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n (g s).1) = r + i := by rw [hgp]; exact ob2Beta_blk s.2
  have hbs' : betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n (g s').1) = r + i := by rw [hgp]; exact ob2Beta_blk s'.2
  by_cases h1 : betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n x.1) < betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n (g s).1)
  · rw [hBk h1, zero_mul]
  by_cases h2 : betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n (g s').1) < betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n x.1)
  · rw [hBk' h2, mul_zero]
  exfalso
  rw [hbs] at h1
  rw [hbs'] at h2
  have hpx := framePos_lt hk x.2
  generalize hpxd : LocE.fPos k₀ c n x.1 = px at h1 h2 hpx
  unfold betaExponentOfRanks at h1 h2
  by_cases hxr : px < r
  · rw [if_pos hxr] at h1
    have := (symIndex_lt_iff hr.le).2 hxr
    omega
  · rw [if_neg hxr] at h1 h2
    have hq1 : (px - r) / t = i := by omega
    have hlo : i * t ≤ px - r := by rw [← hq1]; exact Nat.div_mul_le_self _ _
    have hhi : px - r < (i + 1) * t := (Nat.div_lt_iff_lt_mul ht).1 (by omega)
    rw [Nat.succ_mul] at hhi
    apply hx
    refine Finset.mem_image.2 ⟨⟨px - r - i * t, by omega⟩, Finset.mem_univ _, ?_⟩
    rw [hg]
    apply Fin.ext
    show LocE.fIdx k₀ c n (r + i * t + (px - r - i * t)) = x.1
    rw [show r + i * t + (px - r - i * t) = px by omega, ← hpxd, frameIndex_framePos hk x.2]
end Formalism.L2.Col
