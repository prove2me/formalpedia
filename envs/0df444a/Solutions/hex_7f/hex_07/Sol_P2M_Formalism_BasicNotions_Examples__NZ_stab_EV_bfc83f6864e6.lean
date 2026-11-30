-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_stab_EV_bfc83f6864e6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T11:22:08.313247+00:00
-- url     : https://prove2.me/submissions/805ed7a1-27b9-4c46-82ff-15f22fae2738

import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
import Definitions.hex_97.hex_f1.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_DeterminantTwistRowActionMem
import Definitions.hex_7c.hex_41.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevH
import Theorems.hex_f2.hex_df.Thm_P2M_Formalism_BasicNotions_Examples__NZ_levB_EV_bdfbed22a683
import Theorems.hex_85.hex_e9.Thm_P2M_Formalism_BasicNotions_Examples__NZ_standardTuple_isLattice_dea7c7d11dfc
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_e7.hex_ed.Thm_Formalism_L2_G_Cmp_equivSys_HtupW
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_b5.hex_cf.Thm_Formalism_MainNotions_G_LatticeSystems_ja_p_nonunit
import Theorems.hex_45.hex_d7.Thm_Formalism_MainNotions_G_LatticeSystems_jd_actX_mul
import Theorems.hex_50.hex_ec.Thm_Formalism_MainNotions_G_LatticeSystems_jd_actX_one
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul_mul
import Theorems.hex_a6.hex_0b.Thm_Formalism_MainNotions_G_LatticeSystems_jd_smul_one
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2e.hex_07.Thm_P2M_Formalism_BasicNotions_Examples__NZ_EV_mem_3e230a965319
import Theorems.hex_3c.hex_ae.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eval_EV_97b3e2b3284f
import Theorems.hex_29.hex_4e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eval_int_62d8f4d0cf3e
import Theorems.hex_1d.hex_7f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_htupW_int_48b65c1f6133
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf) (hp : (p : Kf) ≠ 0)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (v0 : Fin P.nV) (γ : (levB P hp).Γ) (hγ : (levB P hp).smul γ (standardTuple P) = standardTuple P) :
    ((levB P hp).χ γ : O) • (levB P hp).actX γ (EV P) = EV P := by
  have hmem : ∀ g : (levB P hp).Γ, (levB P hp).smul g (standardTuple P) = standardTuple P →
      ∃ z : ℤ, ((levB P hp).χ g : O) • (levB P hp).actX g (EV P) = (p : Kf) ^ z • EV P ∧
        (p : Kf) ^ z ∈ (algebraMap O Kf).range := by
    intro g hg
    obtain ⟨z, hz⟩ := levB_EV P hp g
    refine ⟨z, hz, ?_⟩
    have h1 := Formalism.L2.G.Cmp.equivSys_HtupW (gatU P hp) () g (standardTuple P) (standardTuple_isLattice P) (EV P) (EV_mem P)
    have h1' : ((levB P hp).χ g : O) • (levB P hp).actX g (EV P) ∈ P.HtupW (standardTuple P) := by
      have : (gatU P hp).P.HtupW ((gatU P hp).lev () |>.smul g (standardTuple P)) = P.HtupW (standardTuple P) := by
        show P.HtupW ((levB P hp).smul g (standardTuple P)) = _
        rw [hg]
      rw [← this]; exact h1
    rw [hz] at h1'
    have h2 := eval_int P _ (htupW_int P _ h1')
    rwa [smul_eval, eval_EV, mul_one] at h2
  obtain ⟨z, hz, ha⟩ := hmem γ hγ
  have hγ' : (levB P hp).smul γ⁻¹ (standardTuple P) = L0 P := by
    conv_lhs => rw [← hγ, ← jd_smul_mul, inv_mul_cancel, jd_smul_one]
  obtain ⟨z', hz', hb⟩ := hmem γ⁻¹ hγ'
  have e1 : ((levB P hp).χ γ⁻¹ : O) • (levB P hp).actX γ⁻¹ (((levB P hp).χ γ : O) • (levB P hp).actX γ (EV P)) =
      EV P := by
    rw [LinearMap.map_smul_of_tower, smul_comm, ← LinearMap.comp_apply, ← jd_actX_mul, inv_mul_cancel, jd_actX_one,
      LinearMap.id_apply, smul_smul, ← Units.val_mul, ← map_mul]
    simp
  rw [hz, LinearMap.map_smul_of_tower, smul_comm, hz', smul_smul] at e1
  have e2 := congrArg (eval (idPt P)) e1
  rw [smul_eval, eval_EV, mul_one] at e2
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  have hpn : ¬ IsUnit (p : (gatU P hp).O) := ja_p_nonunit (gatU P hp) v0
  haveI := (P.setting v0).frac_O
  have hab : a * b = 1 := IsFractionRing.injective O Kf (by rw [map_mul, ha, hb, e2, map_one])
  have hzero : z = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨n, hn'⟩ : ∃ n : ℕ, -z = (n : ℤ) + 1 := ⟨(-z - 1).toNat, by omega⟩
      have h3 : (p : Kf) ^ z' = (p : Kf) ^ ((n : ℤ) + 1) := by
        rw [← hn', zpow_neg]; exact eq_inv_of_mul_eq_one_right e2
      rw [zpow_add_one₀ hp, zpow_natCast, ← pow_succ] at h3
      have hb' : b = (p : O) ^ (n + 1) := IsFractionRing.injective O Kf (by rw [hb, h3, map_pow, map_natCast])
      have hub : IsUnit b := IsUnit.of_mul_eq_one a (by rw [mul_comm]; exact hab)
      rw [hb'] at hub
      exact hpn ((isUnit_pow_iff (by omega)).mp hub)
    · obtain ⟨n, hn'⟩ : ∃ n : ℕ, z = (n : ℤ) + 1 := ⟨(z - 1).toNat, by omega⟩
      have h3 : (p : Kf) ^ z = (p : Kf) ^ (n + 1) := by rw [hn', zpow_add_one₀ hp, zpow_natCast, ← pow_succ]
      have ha' : a = (p : O) ^ (n + 1) := IsFractionRing.injective O Kf (by rw [ha, h3, map_pow, map_natCast])
      have hua : IsUnit a := IsUnit.of_mul_eq_one b hab
      rw [ha'] at hua
      exact hpn ((isUnit_pow_iff (by omega)).mp hua)
  rw [hz, hzero, zpow_zero, one_smul]
end Formalism.BasicNotions.Examples₂.NZ
