-- Prove2me | solution 1 for GlobalTheory.HerrClass.mem_of_tors_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:58:44.001069+00:00
-- url     : https://prove2.me/submissions/44ace3af-a336-4529-bbea-bf673e277f9c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace
import Theorems.hex_ad.hex_1b.Thm_GlobalTheory_HerrClass_exists_norm_eq
import Theorems.hex_db.hex_7a.Thm_GlobalTheory_HerrClass_lev_mono
import Theorems.hex_7b.hex_9f.Thm_GlobalTheory_HerrClass_norm_pow_sub_one
import Theorems.hex_95.hex_a2.Thm_GlobalTheory_HerrClass_mem_of_gen
import Theorems.hex_8a.hex_10.Thm_GlobalTheory_HerrClass_GK_le_fix
import Theorems.hex_3b.hex_67.Thm_GlobalTheory_HerrClass_exists_principal
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_d5.hex_01.Thm_GlobalTheory_Cyc_cyc_basic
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
open GlobalTheory GlobalTheory.HerrClass
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.HerrClass
theorem _root_.solution {act : GQ l →* (PadicComplex l ≃+* PadicComplex l)} {χ : GQ l →* ℚ_[l]ˣ}
    (ha : IsActC act) (hχ : IsCyc χ) (K : FinExt l) (hH : Hinf K ≤ GK K) {j₀ N d : ℕ}
    (hj : Lev l j₀) (hN : ¬ l ∣ N) (hd : ¬ l ∣ d)
    (hpow : ∀ g ∈ GK K, ‖(χ g : ℚ_[l]) ^ N - 1‖ ≤ (l : ℝ) ^ (-(j₀ : ℤ)))
    (hNd : ∀ g ∈ GK K, χ g ^ N = 1 → χ g ^ d = 1)
    (U : Subgroup ↥(GK K)) (hU : IsClosed (U : Set ↥(GK K)))
    (htor : ∀ g : ↥(GK K), χ g ^ N = 1 → g ∈ U) (γ : ↥(GK K)) (hγU : γ ∈ U)
    (hγ : ∀ g : ↥(GK K), ‖(χ g : ℚ_[l]) ^ d - 1‖ ≤ ‖(χ γ : ℚ_[l]) ^ d - 1‖) (g : ↥(GK K)) :
    g ∈ U := by
  obtain ⟨-, -, hG⟩ := cyc_basic l χ hχ
  have dec : ∀ x : ↥(GK K), ∃ x' : ↥(GK K), ‖(χ x' : ℚ_[l]) - 1‖ ≤ (l : ℝ) ^ (-(j₀ : ℤ)) ∧
      x * x'⁻¹ ∈ U ∧ ‖(χ x : ℚ_[l]) ^ d - 1‖ = ‖(χ x' : ℚ_[l]) - 1‖ := by
    intro x
    obtain ⟨x', hx', h1, h2⟩ := exists_principal ha hχ K hH hj hN hpow x x.2
    have h2' : χ x' ^ N = χ x ^ N := Units.ext (by simpa using h2)
    have h3 : χ ((x * (⟨x', hx'⟩ : ↥(GK K))⁻¹ : ↥(GK K)) : GQ l) ^ N = 1 := by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_pow, inv_pow, h2',
        mul_inv_cancel]
    refine ⟨⟨x', hx'⟩, h1, htor _ h3, ?_⟩
    have h4 := hNd _ (x * (⟨x', hx'⟩ : ↥(GK K))⁻¹).2 h3
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, mul_pow, inv_pow,
      mul_inv_eq_one] at h4
    rw [← Units.val_pow_eq_pow_val, h4, Units.val_pow_eq_pow_val, norm_pow_sub_one hj h1 hd]
  obtain ⟨g', h1, h2, h3⟩ := dec g
  obtain ⟨γ', k1, k2, k3⟩ := dec γ
  have hγ' : γ' ∈ U := by simpa using mul_mem (inv_mem k2) hγU
  have hle := hγ g
  rw [h3, k3] at hle
  suffices g' ∈ U by simpa using mul_mem h2 this
  by_cases h0 : (χ γ' : ℚ_[l]) - 1 = 0
  · rw [h0, norm_zero, norm_le_zero_iff, sub_eq_zero] at hle
    have : χ g' = 1 := Units.ext hle
    exact htor _ (by rw [this, one_pow])
  obtain ⟨j, hjj, e⟩ := exists_norm_eq h0 k1
  refine mem_of_gen ha hχ K (lev_mono hj hjj) (GK K).subtype Topology.IsInducing.subtypeVal U hU
    (fun h hh => ⟨⟨h, hH hh⟩, htor _ ?_, rfl⟩) γ' hγ'
    ⟨((hG K _ (GK_le_fix K γ'.2)).1 j).2 e.le, e⟩ g'
    (((hG K _ (GK_le_fix K g'.2)).1 j).2 (hle.trans e.le))
  rw [(hG K h (GK_le_fix K (hH hh))).2.1 hh, one_pow]
end GlobalTheory.HerrClass
