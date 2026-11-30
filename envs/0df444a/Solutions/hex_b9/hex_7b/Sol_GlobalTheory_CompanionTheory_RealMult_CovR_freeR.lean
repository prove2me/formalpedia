-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealMult.CovR.freeR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:07:35.107853+00:00
-- url     : https://prove2.me/submissions/0119b9cf-1a01-4d19-ad45-39e13526a780

import Mathlib
import Definitions.hex_93.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairStructureOnLine
import Definitions.hex_8d.hex_9f.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_GeneralizedVermaModulePolynomial
import Definitions.hex_12.hex_a6.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_CreAnnApply
import Definitions.hex_4d.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_MemFiltOfWords
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_b7.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoverByAcyclicPair
import Theorems.hex_24.hex_f5.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_FW_mono
import Theorems.hex_02.hex_18.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_FW_exh
import Theorems.hex_ca.hex_79.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_rT_mem
import Theorems.hex_0f.hex_ca.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_lT_mem
import Theorems.hex_4d.hex_af.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_rT_low
import Theorems.hex_f9.hex_9f.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_lT_low
import Theorems.hex_ea.hex_c1.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_rT_zero
import Theorems.hex_96.hex_6a.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_lT_zero
import Theorems.hex_53.hex_5a.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_rT_lT_comm
import Theorems.hex_b3.hex_4e.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_rT_mul
import Theorems.hex_4a.hex_2d.Thm_GlobalTheory_CompanionTheory_RealMult_CovR_lT_mul
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_b2.hex_bb.Thm_CompanionTheory_D_LK_free_all
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_52.hex_b6.Thm_GlobalTheory_CompanionTheory_DSICKoszul_euler_filt
import Theorems.hex_9f.hex_1a.Thm_GlobalTheory_CompanionTheory_DSICKoszul_homotopy_ring
import Theorems.hex_0d.hex_c6.Thm_GlobalTheory_CompanionTheory_DSICKoszul_mem_filt_succ
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_3b.hex_50.Thm_GlobalTheory_OpTrace_IsTraceClass_add
import Theorems.hex_e7.hex_e9.Thm_GlobalTheory_Orb_HasOrbInt_add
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open Finset
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealMult GlobalTheory.CompanionTheory.RealMult.CovR
open GlobalTheory.CompanionTheory.RealMult
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
open GlobalTheory.CompanionTheory.DSICKoszul (homotopy_ring filt mem_filt_succ euler_filt)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.RealMult.CovR
theorem _root_.solution (n : ℕ) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (P1 P2 : Fin n → Fin n → Module.End ℂ W)
    (χ : W →ₗ[ℂ] ℂ) (w₀ : W) (a d : Ix n → Module.End ℂ W) (Fil : ℕ → Submodule ℂ W),
    Pair2 P1 P2 ∧ χ w₀ = 1 ∧ (∀ c e w, χ (P1 c e w) = 0) ∧ (∀ c e w, χ (P2 c e w) = 0) ∧
      FiltR (rl P1 P2) a d Fil := by
  obtain ⟨Z, _, _, M, χ, z₀, a, d, Fil, hM, h1, h0, hF⟩ := CompanionTheory.D.LK.free_all n n
  let R : Module.End ℂ Z → Module.End ℂ (Z ⊗[ℂ] Z) := fun T => T.rTensor Z
  let L : Module.End ℂ Z → Module.End ℂ (Z ⊗[ℂ] Z) := fun T => T.lTensor Z
  have hRL : ∀ S T, R S * L T = L T * R S := fun S T => (rT_lT_comm S T).eq
  have hR1 : R 1 = 1 := LinearMap.rTensor_id _ _
  have hL1 : L 1 = 1 := LinearMap.lTensor_id _ _
  have hR0 : R 0 = 0 := LinearMap.rTensor_zero _
  have hL0 : L 0 = 0 := LinearMap.lTensor_zero _
  have hRm : ∀ S T, R (S * T) = R S * R T := rT_mul
  have hLm : ∀ S T, L (S * T) = L S * L T := lT_mul
  have hRs : ∀ S T, R (S - T) = R S - R T := fun S T => LinearMap.rTensor_sub _ _
  have hLs : ∀ S T, L (S - T) = L S - L T := fun S T => LinearMap.lTensor_sub _ _
  let χ' : Z ⊗[ℂ] Z →ₗ[ℂ] ℂ := LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map χ χ
  have hχ : ∀ z w, χ' (z ⊗ₜ w) = χ z * χ w := fun z w => by simp [χ']
  let aR : Ix n → Module.End ℂ (Z ⊗[ℂ] Z) := fun i => if i.1 then R (a i.2) + L (a i.2) else L (a i.2)
  let dR : Ix n → Module.End ℂ (Z ⊗[ℂ] Z) := fun i => if i.1 then R (d i.2) else L (d i.2) - R (d i.2)
  have hda : ∀ p q : Pos n, d p * a q = a q * d p + if p = q then 1 else 0 := fun p q => by
    rw [← hF.da p q p.1.1.2]; abel
  have hr : ∀ p q : Pos n, R (d p) * R (a q) = R (a q) * R (d p) + if p = q then 1 else 0 := fun p q => by
    have := congrArg R (hda p q)
    by_cases h : p = q
    · simpa [h, hRm, ← hR1, R, LinearMap.rTensor_add] using this
    · simpa [h, hRm, hR0, R, LinearMap.rTensor_add] using this
  have hl : ∀ p q : Pos n, L (d p) * L (a q) = L (a q) * L (d p) + if p = q then 1 else 0 := fun p q => by
    have := congrArg L (hda p q)
    by_cases h : p = q
    · simpa [h, hLm, ← hL1, L, LinearMap.lTensor_add] using this
    · simpa [h, hLm, hL0, L, LinearMap.lTensor_add] using this
  have hcomR : ∀ {S T : Module.End ℂ Z}, Commute S T → Commute (R S) (R T) := fun h => by
    show _ * _ = _ * _
    rw [← hRm, ← hRm, h.eq]
  have hcomL : ∀ {S T : Module.End ℂ Z}, Commute S T → Commute (L S) (L T) := fun h => by
    show _ * _ = _ * _
    rw [← hLm, ← hLm, h.eq]
  have hRLc : ∀ S T, Commute (R S) (L T) := fun S T => rT_lT_comm S T
  refine ⟨Z ⊗[ℂ] Z, inferInstance, inferInstance, fun c e => R (M c e), fun c e => L (M c e), χ', z₀ ⊗ₜ z₀, aR, dR,
    FW Fil, ⟨?_, ?_, ?_⟩, by simp [hχ, h1], ?_, ?_, ⟨?_, ?_, ?_, FW_mono Fil, FW_exh Fil hF.mono hF.exh, ?_, ?_, ?_, ?_⟩⟩
  · intro a' b c e
    have := congrArg R (hM a' b c e)
    rw [hRs, hRm, hRm, hRs] at this
    rw [this]
    split_ifs <;> simp [hR0]
  · intro a' b c e
    have := congrArg L (hM a' b c e)
    rw [hLs, hLm, hLm, hLs] at this
    rw [this]
    split_ifs <;> simp [hL0]
  · exact fun a' b c e => hRL _ _
  · intro c e t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp [R, hχ, h0]
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  · intro c e t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp [L, hχ, h0]
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]
  · rintro ⟨s, p⟩ ⟨t, q⟩
    have c1 := hF.a_comm p q
    cases s <;> cases t <;> simp only [aR, Bool.false_eq_true, if_false, if_true]
    · exact hcomL c1
    · exact (hRLc _ _).symm.add_right (hcomL c1) |>.symm.symm
    · exact (hRLc _ _).add_left (hcomL c1)
    · exact ((hcomR c1).add_right (hRLc _ _)).add_left ((hRLc _ _).symm.add_right (hcomL c1))
  · rintro ⟨s, p⟩ ⟨t, q⟩
    have c1 := hF.d_comm p q
    cases s <;> cases t <;> simp only [dR, Bool.false_eq_true, if_false, if_true]
    · exact ((hcomL c1).sub_right (hRLc _ _).symm).sub_left ((hRLc _ _).sub_right (hcomR c1))
    · exact (hRLc _ _).symm.sub_left (hcomR c1)
    · exact (hRLc _ _).sub_right (hcomR c1)
    · exact hcomR c1
  · rintro ⟨s, p⟩ ⟨t, q⟩
    have c1 := hRL (d p) (a q)
    have c2 := hRL (a q) (d p)
    have r1 := hr p q
    have l1 := hl p q
    cases s <;> cases t <;> simp only [aR, dR, Bool.false_eq_true, if_false, if_true, sub_mul, mul_sub, add_mul, mul_add,
      r1, l1, c1, ← c2, Prod.mk.injEq, reduceCtorEq, false_and, true_and, and_true] <;> by_cases h : p = q <;> simp [h] <;> abel
  · rintro ⟨s, p⟩ k t ht
    cases s
    · exact lT_mem Fil (a p) 1 (fun l z hz => hF.a_mem p l z hz) k t ht
    · exact Submodule.add_mem _ (rT_mem Fil (a p) 1 (fun l z hz => hF.a_mem p l z hz) k t ht)
        (lT_mem Fil (a p) 1 (fun l z hz => hF.a_mem p l z hz) k t ht)
  · rintro ⟨s, p⟩ k t ht
    have h3 : ∀ l, ∀ z ∈ Fil l, (M p.1.1 p.1.2 - a p) z ∈ Fil (l + 0) := fun l z hz => hF.r_mem p l z hz
    cases s
    · have := lT_mem Fil _ 0 h3 k t ht
      simpa [rl, aR, L, LinearMap.lTensor_sub] using this
    · have e1 := rT_mem Fil _ 0 h3 k t ht
      have e2 := lT_mem Fil _ 0 h3 k t ht
      have e3 := Submodule.add_mem _ e1 e2
      show (R (M p.1.1 p.1.2) + L (M p.1.1 p.1.2)) t - (R (a p) + L (a p)) t ∈ FW Fil k
      have e4 : (R (M p.1.1 p.1.2) + L (M p.1.1 p.1.2)) t - (R (a p) + L (a p)) t =
          R (M p.1.1 p.1.2 - a p) t + L (M p.1.1 p.1.2 - a p) t := by
        rw [hRs, hLs]
        simp only [LinearMap.add_apply, LinearMap.sub_apply]
        abel
      rw [e4]
      exact e3
  · rintro ⟨s, p⟩ k t ht
    have e1 := rT_low Fil (d p) (fun l z hz => ?_) (hF.d_zero p) k t ht
    have e2 := lT_low Fil (d p) (fun l z hz => ?_) (hF.d_zero p) k t ht
    · cases s
      · exact Submodule.sub_mem _ e2 e1
      · exact e1
    · exact hF.d_mem p l z hz
    · exact hF.d_mem p l z hz
  · rintro ⟨s, p⟩ t ht
    have e1 := rT_zero Fil (d p) (hF.d_zero p) t ht
    have e2 := lT_zero Fil (d p) (hF.d_zero p) t ht
    cases s
    · simp only [dR, Bool.false_eq_true, if_false, LinearMap.sub_apply]
      rw [show R (d p) t = 0 from e1, show L (d p) t = 0 from e2, sub_zero]
    · simpa [dR, R] using e1
end GlobalTheory.CompanionTheory.RealMult.CovR
