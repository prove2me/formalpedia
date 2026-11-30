-- Prove2me | solution 1 for GlobalTheory.NormOneChar.exists_involution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:07:31.787995+00:00
-- url     : https://prove2.me/submissions/dae7db3e-f1d2-4324-a066-c57778995bb5

import Mathlib
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsContinuousCircleCharExtension
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_fd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemRangeOfOneTmulMem
import Definitions.hex_a3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRootNear
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Theorems.hex_b2.hex_f8.Thm_GlobalTheory_NormOneChar_eq_zero_of_small
import Theorems.hex_7a.hex_9d.Thm_GlobalTheory_NormOneChar_exists_idem_at
import Theorems.hex_d5.hex_08.Thm_GlobalTheory_NormOneChar_bar_tmul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open GlobalTheory GlobalTheory.NormOneChar
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.CharFin
open scoped TensorProduct nonZeroDivisors
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E} (c : E ≃ₐ[F] E)
namespace GlobalTheory.NormOneChar
theorem _root_.solution (hc : ∀ (φ : E →+* ℂ) (y : E), φ (c y) = starRingEnd ℂ (φ y)) (g p : ℕ)
    (hg : 2 < g) (hp : 2 < p) (h : Nat.Coprime g p) :
    ∃ x : (RA F E)ˣ, x * x = 1 ∧ x ∈ congOne c g ∧ x ∉ ratOne c ⊔ congOne c (g * p) := by
  obtain ⟨a, f, hf, f', hf', h1, h2, h3⟩ := exists_idem_at F E g p h
  set e : RA F E := a ⊗ₜ[F] (1 : E) with he
  have hee : e * e = e := by rw [he, Algebra.TensorProduct.tmul_mul_tmul, h1, mul_one]
  have hbe : bar c e = e := by rw [he, bar_tmul, map_one]
  have hsq : (1 - 2 * e) * (1 - 2 * e) = 1 := by linear_combination 4 * hee
  have two : (2 : RA F E) ∈ hatRing F E := by exact_mod_cast natCast_mem (hatRing F E) 2
  let x : (RA F E)ˣ := Units.mkOfMulEqOne _ _ hsq
  have hx : (x : RA F E) = 1 - 2 * e := rfl
  have hxg : x ∈ congOne c g := by
    refine ⟨⟨-(2 * f'), neg_mem (mul_mem two hf'), ?_⟩, ?_⟩
    · rw [hx]; linear_combination (-2) * h3
    · rw [hx, map_sub, map_one, map_mul, map_ofNat, hbe, hsq]
  refine ⟨x, Units.ext hsq, hxg, fun hm => ?_⟩
  obtain ⟨r, ⟨⟨y, hy⟩, hr⟩, k, hk, hrk⟩ := Subgroup.mem_sup.1 hm
  have hkg : k ∈ congOne c g := by
    obtain ⟨⟨w, hw, ew⟩, hn⟩ := hk
    exact ⟨⟨p * w, mul_mem (natCast_mem _ p) hw, by rw [ew, Nat.cast_mul, mul_assoc]⟩, hn⟩
  have hrg : r ∈ congOne c g := by
    rw [eq_mul_inv_of_mul_eq hrk]; exact mul_mem hxg (inv_mem hkg)
  have : Nontrivial (RA F E) := nontrivial_of_ne 1 0 fun h0 => one_ne_zero
    (eq_zero_of_small F E hg 1 0 (zero_mem _) (by rw [map_one, mul_zero, h0]) fun φ => by simp)
  have hinj : Function.Injective (diag F E) := (diag F E).injective
  have hyn : y * c y = 1 := hinj (by rw [map_mul, map_one, ← hr, hy]; rfl)
  obtain ⟨⟨w, hw, ew⟩, -⟩ := hrg
  have hy1 : y - 1 = 0 := eq_zero_of_small F E hg _ w hw (by rw [map_sub, map_one, ← hy, ew]) fun φ => by
    have h4 := congrArg (fun z => ‖φ z‖) hyn
    simp only [map_mul, hc, norm_mul, Complex.norm_conj, map_one, norm_one] at h4
    have h5 : ‖φ y‖ = 1 := by nlinarith [norm_nonneg (φ y)]
    rw [map_sub, map_one]
    refine (norm_sub_le _ _).trans ?_
    rw [h5, norm_one]; norm_num
  have hr1 : r = 1 := Units.ext (by rw [hy, sub_eq_zero.1 hy1, map_one]; rfl)
  rw [hr1, one_mul] at hrk
  obtain ⟨⟨w', hw', ew'⟩, -⟩ := hk
  rw [hrk, hx, Nat.cast_mul] at ew'
  have h6 : (2 : E) = 0 := eq_zero_of_small F E hp _ (2 * f - g * w')
    (sub_mem (mul_mem two hf) (mul_mem (natCast_mem _ g) hw'))
    (by rw [map_ofNat]; linear_combination 2 * h2 - ew') fun φ => by simp [map_ofNat]
  exact two_ne_zero h6
end GlobalTheory.NormOneChar
