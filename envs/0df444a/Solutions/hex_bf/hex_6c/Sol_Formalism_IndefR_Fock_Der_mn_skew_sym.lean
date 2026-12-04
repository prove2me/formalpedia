-- Prove2me | solution 1 for Formalism.IndefR.Fock.Der.mn_skew_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:39:18.805317+00:00
-- url     : https://prove2.me/submissions/c4196ebc-cc8e-4ebe-87bf-e5e82160ef4d

import Definitions.hex_c7.hex_59.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_NormDeltaLowOfFockDeltaLow
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_06.hex_7a.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_QuadraticOperatorPureTensor
import Theorems.hex_f8.hex_e6.Thm_Formalism_IndefR_Fock_Der_mn_F
import Theorems.hex_df.hex_d5.Thm_Formalism_IndefR_Fock_Der_lie_entry
import Theorems.hex_41.hex_6b.Thm_Formalism_IndefR_Fock_Der_sum_single_mul
import Theorems.hex_92.hex_7a.Thm_Formalism_IndefR_Fock_Der_single_mul_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a6.hex_58.Thm_Formalism_IndefR_Fock_Alg_eps_prod
import Theorems.hex_3b.hex_00.Thm_Formalism_IndefR_Fock_Alg_onb_data
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Matrix MeasureTheory
open scoped ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Der
open Formalism.IndefR.Fock.Sk
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {m n : ℕ}
namespace Formalism.IndefR.Fock.Der
theorem _root_.solution {pS pT : ℕ} {GS sS BS XS : Matrix (Fin n) (Fin n) ℂ} {GT sT BT XT : Matrix (Fin m) (Fin m) ℂ}
    (hS : IsONBasis GS sS BS pS) (hT : IsONBasis GT sT BT pT) (hXS : XSᴴ * GS + GS * XS = 0)
    (hXT : XTᴴ * GT + GT * XT = 0) (k l : Fin m × Fin n) :
    mCoef sS BS XS sT BT XT pS pT l k = -starRingEnd ℂ (mCoef sS BS XS sT BT XT pS pT k l) ∧
      nCoef sS BS XS sT BT XT pS pT l k = nCoef sS BS XS sT BT XT pS pT k l := by
  obtain ⟨εS, hεS, hYS⟩ := lie_entry hS hXS
  obtain ⟨εT, hεT, hYT⟩ := lie_entry hT hXT
  obtain ⟨-, -, h1S, h2S, -⟩ := Formalism.IndefR.Fock.Alg.onb_data hS
  obtain ⟨-, -, h1T, h2T, -⟩ := Formalism.IndefR.Fock.Alg.onb_data hT
  have hεS2 : ∀ a, (εS a : ℂ) * εS a = 1 := fun a => by rcases hεS a with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hεT2 : ∀ a, (εT a : ℂ) * εT a = 1 := fun a => by rcases hεT a with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  have hW : ∀ l : Fin m × Fin n, BT⁻¹ * adX XS XT (unitMap BS BT l.1 l.2) * BS =
      (BT⁻¹ * XT * BT) * Matrix.single l.1 l.2 (1 : ℂ) - Matrix.single l.1 l.2 (1 : ℂ) * (BS⁻¹ * XS * BS) := by
    intro l
    simp only [adX, unitMap, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [h1S, Matrix.mul_one, ← Matrix.mul_assoc BT⁻¹ BT, h1T, Matrix.one_mul]

  have ha : ∀ k l : Fin m × Fin n, (BT⁻¹ * adX XS XT (unitMap BS BT l.1 l.2) * BS) k.1 k.2 =
      (if l.2 = k.2 then (BT⁻¹ * XT * BT) k.1 l.1 else 0) - (if l.1 = k.1 then (BS⁻¹ * XS * BS) l.2 k.2 else 0) := by
    intro k l
    rw [hW, Matrix.sub_apply, sum_single_mul, single_mul_sum]
  have hF : ∀ k l : Fin m × Fin n, fCoord BS BT pS pT (adX XS XT (unitMap BS BT l.1 l.2)) k =
      twF pS pT k ((BT⁻¹ * adX XS XT (unitMap BS BT l.1 l.2) * BS) k.1 k.2) := fun k l => rfl
  have hrel : ∀ k l : Fin m × Fin n, (BT⁻¹ * adX XS XT (unitMap BS BT k.1 k.2) * BS) l.1 l.2 =
      -(((εT l.1 : ℂ) * εS l.2) * ((εT k.1 : ℂ) * εS k.2)) *
        starRingEnd ℂ ((BT⁻¹ * adX XS XT (unitMap BS BT l.1 l.2) * BS) k.1 k.2) := by
    rintro ⟨k1, k2⟩ ⟨l1, l2⟩
    rw [ha, ha]
    dsimp only
    by_cases h2 : k2 = l2 <;> by_cases h1 : k1 = l1
    · subst h2; subst h1
      simp only [if_true, map_sub, Complex.conj_ofReal]
      linear_combination hYT k1 k1 - hYS k2 k2 +
        ((εT k1 : ℂ) * εT k1 * starRingEnd ℂ ((BT⁻¹ * XT * BT) k1 k1)) * hεS2 k2 -
        ((εS k2 : ℂ) * εS k2 * starRingEnd ℂ ((BS⁻¹ * XS * BS) k2 k2)) * hεT2 k1
    · subst h2
      simp only [if_true, if_neg h1, if_neg (Ne.symm h1), sub_zero, Complex.conj_ofReal]
      linear_combination hYT l1 k1 + ((εT l1 : ℂ) * εT k1 * starRingEnd ℂ ((BT⁻¹ * XT * BT) k1 l1)) * hεS2 k2
    · subst h1
      simp only [if_true, if_neg h2, if_neg (Ne.symm h2), zero_sub, map_neg, Complex.conj_ofReal]
      linear_combination (-1 : ℂ) * hYS k2 l2 -
        ((εS k2 : ℂ) * εS l2 * starRingEnd ℂ ((BS⁻¹ * XS * BS) l2 k2)) * hεT2 k1
    · simp only [if_neg h1, if_neg (Ne.symm h1), if_neg h2, if_neg (Ne.symm h2), sub_zero, map_zero, mul_zero]
  have he : ∀ k : Fin m × Fin n, ((εT k.1 : ℂ) * εS k.2) = if PosF pS pT k.1 k.2 then 1 else -1 :=
    fun k => Formalism.IndefR.Fock.Alg.eps_prod hεS hεT k.1 k.2
  rw [(mn_F hS hT l k).1, (mn_F hS hT k l).1, (mn_F hS hT l k).2, (mn_F hS hT k l).2, hF, hF, hrel k l, he, he]
  simp only [twF]
  by_cases hk : PosF pS pT k.1 k.2 <;> by_cases hl : PosF pS pT l.1 l.2 <;>
    simp [hk, hl, map_neg, map_mul, Complex.conj_conj]
end Formalism.IndefR.Fock.Der
