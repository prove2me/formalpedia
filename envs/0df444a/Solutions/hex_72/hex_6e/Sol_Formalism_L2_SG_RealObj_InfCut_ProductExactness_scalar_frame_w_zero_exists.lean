-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.ProductExactness.scalar_frame_w_zero_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:04:07.299603+00:00
-- url     : https://prove2.me/submissions/d5b07029-0157-447c-8933-f8e64cf4d2f9

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_c2.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameWZeroExists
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
import Theorems.hex_61.hex_4f.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_add_l
import Theorems.hex_5c.hex_96.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_add_r
import Theorems.hex_85.hex_2c.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_cj
import Theorems.hex_ba.hex_f7.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_smul_l
import Theorems.hex_88.hex_d0.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_smul_r
import Theorems.hex_c4.hex_9c.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_zero_of_cj
import Theorems.hex_6e.hex_be.Thm_Formalism_L2_SG_RealObj_InfCut_UnitaryIsometries_hJ_self_conj
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
import Theorems.hex_07.hex_a4.Thm_P2M_Formalism_L2_SG_PoincareInHH_Cut_card_le_of_orth__f0216940bac2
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
open scoped ComplexConjugate ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
variable {n r : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
theorem _root_.solution (k : ℕ) (e p : Fin r → Fin n → ℂ) (z : Fin n → ℂ) (T : ℝ)
    (hdim : n = 2 * r + 1 + k) (hk : 1 ≤ k) (hsig : (Finset.univ.filter fun i => ε i = false).card = r + 1)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hep : ∀ a b, hJ ε (e a) (p b) = if a = b then 1 else 0)
    (hpp : ∀ a b, hJ ε (p a) (p b) = 0) (hez : ∀ a, hJ ε (e a) z = 0) (hzp : ∀ b, hJ ε z (p b) = 0)
    (hzz : hJ ε z z = -(T : ℂ)) (hT : 0 < T) :
    ∃ w, hJ ε w w = 1 ∧ (∀ a, hJ ε (e a) w = 0) ∧ (∀ a, hJ ε (p a) w = 0) ∧ hJ ε z w = 0 := by
  classical
  have hsl : ∀ x x' y : Fin n → ℂ, hJ ε (x - x') y = hJ ε x y - hJ ε x' y := by
    intro x x' y
    rw [sub_eq_add_neg, ← neg_one_smul ℂ x', hJ_add_l, hJ_smul_l, map_neg, map_one]
    ring
  have hsr : ∀ x y y' : Fin n → ℂ, hJ ε x (y - y') = hJ ε x y - hJ ε x y' := by
    intro x y y'
    rw [sub_eq_add_neg, ← neg_one_smul ℂ y', hJ_add_r, hJ_smul_r]
    ring
  have hpe : ∀ a b, hJ ε (p a) (e b) = if a = b then 1 else 0 := by
    intro a b
    rw [hJ_cj ε (p a) (e b), hep]
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg (Ne.symm h), if_neg h, map_zero]
  have hpz : ∀ a, hJ ε (p a) z = 0 := fun a => hJ_zero_of_cj ε (hzp a)
  have hze : ∀ a, hJ ε z (e a) = 0 := fun a => hJ_zero_of_cj ε (hez a)
  let Ψ : (Fin n → ℂ) →ₗ[ℂ] (Fin r → ℂ) × (Fin r → ℂ) × ℂ :=
    { toFun := fun y => (fun a => hJ ε (e a) y, fun a => hJ ε (p a) y, hJ ε z y)
      map_add' := fun y y' => by
        simp only [hJ_add_r]
        rfl
      map_smul' := fun c y => by
        simp only [hJ_smul_r, RingHom.id_apply]
        rfl }
  have hker : LinearMap.ker Ψ ≠ ⊥ := by
    apply LinearMap.ker_ne_bot_of_finrank_lt
    simp only [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]
    omega
  obtain ⟨ξ, hξk, hξ0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hΨ : Ψ ξ = 0 := hξk
  have hξe : ∀ a, hJ ε (e a) ξ = 0 := fun a => congrFun (congrArg Prod.fst hΨ) a
  have hξp : ∀ a, hJ ε (p a) ξ = 0 := fun a => congrFun (congrArg (fun t => t.2.1) hΨ) a
  have hξz : hJ ε z ξ = 0 := congrArg (fun t => t.2.2) hΨ
  let nv : Fin (r + 1) → Fin n → ℂ := fun j =>
    if h : (j : ℕ) < r then e ⟨j, h⟩ - p ⟨j, h⟩ else z
  have horth : ∀ j k, j ≠ k → hJ ε (nv j) (nv k) = 0 := by
    intro j k hjk
    simp only [nv]
    split_ifs with h1 h2 h2
    · have hab : (⟨j, h1⟩ : Fin r) ≠ ⟨k, h2⟩ := fun h => hjk (Fin.ext (by simpa using congrArg Fin.val h))
      rw [hsl, hsr, hsr, hee, hep, hpe, hpp]
      simp [hab]
    · rw [hsl, hez, hpz, sub_zero]
    · rw [hsr, hze, hzp, sub_zero]
    · exact absurd (Fin.ext (by omega)) hjk
  have hneg : ∀ j, (hJ ε (nv j) (nv j)).re < 0 := by
    intro j
    simp only [nv]
    split_ifs with h1
    · rw [hsl, hsr, hsr, hee, hep, hpe, hpp]
      norm_num
    · rw [hzz, Complex.neg_re, Complex.ofReal_re]
      linarith
  have hnvξ : ∀ j, hJ ε (nv j) ξ = 0 := by
    intro j
    simp only [nv]
    split_ifs with h1
    · rw [hsl, hξe, hξp, sub_zero]
    · exact hξz
  have hpos : 0 < (hJ ε ξ ξ).re := by
    by_contra hle
    push_neg at hle
    have h := Formalism.L2.SG.PoincareInHH.Cut.card_le_of_orth' ε (r + 1) nv ξ horth hneg hnvξ hle hξ0
    rw [hsig] at h
    omega
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, hJ ε ξ ξ = ρ := ⟨_, (Complex.conj_eq_iff_re.1 (hJ_self_conj ε ξ)).symm⟩
  have hρ0 : 0 < ρ := by rw [hρ, Complex.ofReal_re] at hpos; exact hpos
  refine ⟨(((Real.sqrt ρ)⁻¹ : ℝ) : ℂ) • ξ, ?_, ?_, ?_, ?_⟩
  · rw [hJ_smul_l, hJ_smul_r, Complex.conj_ofReal, hρ, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_eq_one, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hρ0.le, inv_mul_cancel₀ hρ0.ne']
  · intro a
    rw [hJ_smul_r, hξe a, mul_zero]
  · intro a
    rw [hJ_smul_r, hξp a, mul_zero]
  · rw [hJ_smul_r, hξz, mul_zero]
end Formalism.L2.SG.RealObj.InfCut.ProductExactness
