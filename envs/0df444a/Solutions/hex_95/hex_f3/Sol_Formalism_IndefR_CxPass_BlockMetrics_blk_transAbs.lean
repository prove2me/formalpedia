-- Prove2me | solution 1 for Formalism.IndefR.CxPass.BlockMetrics.blk_transAbs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T11:47:40.898294+00:00
-- url     : https://prove2.me/submissions/6e58f1b9-726e-41d6-9376-63cdccab22d3

import Mathlib
import Definitions.hex_15.hex_fc.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassSk
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_50.hex_4e.Def_Formalism_BranchSandwichDivisors_StatementL
import Definitions.hex_ae.hex_e3.Def_Formalism_LocalToGlobal_IndefiniteReal_CxPassMet
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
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


section
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
namespace Formalism.IndefR.CxPass.BlockMetrics
open Formalism.L2.DIV
end Formalism.IndefR.CxPass.BlockMetrics
namespace Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
section Gen
variable {α : Type} [CommRing α] [StarRing α]
end Gen
section Abs
variable {K : Type} [Field K] [StarRing K]
private theorem orthPr_mul_eq_mul_orthPr_of_adjoint {N dg : ℕ} (Hg : Matrix (Fin N) (Fin N) K) (zg : Matrix (Fin N) (Fin dg) K)
    (Pg : Matrix (Fin dg) (Fin N) K) (hPg : Pg = orthPr Hg zg) (hPgO : IsOrthProj Hg zg Pg)
    (RK RK' : Matrix (Fin N) (Fin N) K) (hadj : RK'ᴴ * Hg = Hg * RK) (W : Matrix (Fin dg) (Fin dg) K)
    (hW : RK' * zg = zg * W) (ρ : Matrix (Fin dg) (Fin dg) K) (hzρ : zg * ρ = RK * zg) :
    Pg * RK = ρ * Pg := by
  obtain ⟨h1, h2⟩ := hPgO
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h2
  have key : Pg * RK = ((zgᴴ * Hg * zg)⁻¹ * Wᴴ) * (zgᴴ * Hg) := by
    have e1 : zgᴴ * RK'ᴴ = Wᴴ * zgᴴ := by
      rw [← Matrix.conjTranspose_mul, hW, Matrix.conjTranspose_mul]
    rw [hPg]
    unfold orthPr
    calc (zgᴴ * Hg * zg)⁻¹ * (zgᴴ * Hg) * RK = (zgᴴ * Hg * zg)⁻¹ * (zgᴴ * (Hg * RK)) := by
          simp only [Matrix.mul_assoc]
      _ = (zgᴴ * Hg * zg)⁻¹ * ((zgᴴ * RK'ᴴ) * Hg) := by rw [← hadj]; simp only [Matrix.mul_assoc]
      _ = ((zgᴴ * Hg * zg)⁻¹ * Wᴴ) * (zgᴴ * Hg) := by rw [e1]; simp only [Matrix.mul_assoc]
  have e2 : Pg * RK = Pg * RK * zg * Pg := by
    rw [key]
    calc (zgᴴ * Hg * zg)⁻¹ * Wᴴ * (zgᴴ * Hg) = (zgᴴ * Hg * zg)⁻¹ * Wᴴ * (zgᴴ * Hg * (zg * Pg)) := by
          rw [← h2]
      _ = (zgᴴ * Hg * zg)⁻¹ * Wᴴ * (zgᴴ * Hg) * zg * Pg := by simp only [Matrix.mul_assoc]
  calc Pg * RK = Pg * RK * zg * Pg := e2
    _ = Pg * (RK * zg) * Pg := by simp only [Matrix.mul_assoc]
    _ = Pg * zg * ρ * Pg := by rw [← hzρ]; simp only [Matrix.mul_assoc]
    _ = ρ * Pg := by rw [h1, Matrix.one_mul]
end Abs
section GlobalTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
end GlobalTheory
section BlkK
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
end BlkK
section AtPlace
variable {K : Type} [Field K] [NumberField K] [StarRing K]
end AtPlace
section Main
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
end Main
end Formalism.IndefR.CxPass.BlockMetrics
namespace Formalism.IndefR.CxPass
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.L2.GlobalTheoryTheory.DivPassage
namespace In
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {m : ℕ}
  (I : In K G Pl0 T m)
end In
end Formalism.IndefR.CxPass
end
end

set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.CxPass Formalism.IndefR.CxPass.BlockMetrics
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [StarRing K]
namespace Formalism.IndefR.CxPass.BlockMetrics
theorem _root_.solution {N M dg db : ℕ} (Hg : Matrix (Fin N) (Fin N) K) (Hb : Matrix (Fin M) (Fin M) K)
    (zg : Matrix (Fin N) (Fin dg) K) (zb : Matrix (Fin M) (Fin db) K) (Pg : Matrix (Fin dg) (Fin N) K)
    (Pb : Matrix (Fin db) (Fin M) K) (hPg : Pg = orthPr Hg zg) (hPgO : IsOrthProj Hg zg Pg)
    (hPbO : IsOrthProj Hb zb Pb) (CK : Matrix (Fin N) (Fin M) K) (DK : Matrix (Fin M) (Fin N) K)
    (hDC : DK * CK = 1) (hEadj : (CK * DK)ᴴ * Hg = Hg * (CK * DK)) (c : K) (hHb : c • Hb = CKᴴ * Hg * CK)
    (W : Matrix (Fin dg) (Fin dg) K) (hW : CK * DK * zg = zg * W) (V : Matrix (Fin db) (Fin dg) K)
    (hV : DK * zg = zb * V) (J : Matrix (Fin dg) (Fin db) K) (hzJ : zg * J = CK * zb) :
    Pg * (CK * DK) = (Pg * (CK * DK) * zg) * Pg ∧ Pg * CK = J * Pb := by
  have hP1 : Pg * (CK * DK) = W * Pg :=
    orthPr_mul_eq_mul_orthPr_of_adjoint Hg zg Pg hPg hPgO (CK * DK) (CK * DK) hEadj W hW W hW.symm
  refine ⟨?_, ?_⟩
  · rw [hP1, Matrix.mul_assoc W Pg zg, hPgO.1, Matrix.mul_one]
  · obtain ⟨hb1, hb2⟩ := hPbO
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hb2
    have hHC : Hg * CK = c • (DKᴴ * Hb) := by
      have h3 : DKᴴ * CKᴴ * Hg * CK = Hg * CK := by
        calc DKᴴ * CKᴴ * Hg * CK = (CK * DK)ᴴ * Hg * CK := by rw [Matrix.conjTranspose_mul]
          _ = Hg * (CK * DK) * CK := by rw [hEadj]
          _ = Hg * CK := by rw [Matrix.mul_assoc Hg, Matrix.mul_assoc CK, hDC, Matrix.mul_one]
      rw [← h3, ← Matrix.mul_smul, hHb]
      simp only [Matrix.mul_assoc]
    have e3 : zgᴴ * Hg * CK = c • (Vᴴ * (zbᴴ * Hb)) := by
      conv_lhs => rw [Matrix.mul_assoc, hHC, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.conjTranspose_mul,
        hV, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have key : Pg * CK = (c • ((zgᴴ * Hg * zg)⁻¹ * Vᴴ)) * (zbᴴ * Hb) := by
      rw [hPg]
      unfold orthPr
      calc (zgᴴ * Hg * zg)⁻¹ * (zgᴴ * Hg) * CK = (zgᴴ * Hg * zg)⁻¹ * (zgᴴ * Hg * CK) :=
            Matrix.mul_assoc _ _ _
        _ = (c • ((zgᴴ * Hg * zg)⁻¹ * Vᴴ)) * (zbᴴ * Hb) := by
            rw [e3, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc ((zgᴴ * Hg * zg)⁻¹) Vᴴ]
    have hz : Pg * CK * zb = J := by
      rw [Matrix.mul_assoc, ← hzJ, ← Matrix.mul_assoc, hPgO.1, Matrix.one_mul]
    calc Pg * CK = (c • ((zgᴴ * Hg * zg)⁻¹ * Vᴴ)) * (zbᴴ * Hb) := key
      _ = (c • ((zgᴴ * Hg * zg)⁻¹ * Vᴴ)) * (zbᴴ * Hb * (zb * Pb)) := by rw [← hb2]
      _ = (c • ((zgᴴ * Hg * zg)⁻¹ * Vᴴ)) * (zbᴴ * Hb) * zb * Pb := by simp only [Matrix.mul_assoc]
      _ = Pg * CK * zb * Pb := by rw [← key]
      _ = J * Pb := by rw [hz]
end Formalism.IndefR.CxPass.BlockMetrics
