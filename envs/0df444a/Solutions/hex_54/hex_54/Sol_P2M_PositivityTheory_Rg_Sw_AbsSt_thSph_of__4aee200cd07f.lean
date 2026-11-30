-- Prove2me | solution 1 for P2M_PositivityTheory_Rg_Sw_AbsSt_thSph_of__4aee200cd07f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:03:01.233664+00:00
-- url     : https://prove2.me/submissions/925fa64c-d501-48e4-a861-378d74636f3a

import Mathlib
import Definitions.hex_f9.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphSt
import Definitions.hex_d6.hex_91.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ThSphB
import Theorems.hex_0b.hex_d0.Thm_PositivityTheory_Rg_Sw_AbsSt_integrable_of_cpt
import Theorems.hex_df.hex_50.Thm_PositivityTheory_Rg_Sw_AbsSt_finInt
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_9c.hex_a8.Thm_GlobalTheory_Cont_coeffAt_zero
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Cont.coeffAt_zero
attribute [local simp] GlobalTheory.Doubling.flatSec_self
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
open MeasureTheory Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw
set_option maxHeartbeats 4000000
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution (hA : HelpA) (hC : HelpC) (hKAK : KAK) (hMult : Mult) (hD : DerivativeVacuumDilations) (hSph : Sph)
    (hSZ : SecZero) (hHP : HolParam) (hLC : LC) : ThSph := by
  intro m n ε c t p q e sL ρ hL G _ _ _ _ _ _ Pp Γ ι s₀ Ht sec I Λ hG _ _ μ _ _ g y
  obtain ⟨hAdil, hAuniq, hAcpt, _hAdet, hAF0c, hAV, hAF0⟩ := hA
  obtain ⟨hCrc, hCzero⟩ := hC
  have hKc : IsCompact (univ : Set (KR n)) := hAcpt n
  have hF0 : Continuous (F0 (n := n) p q e) := (hAF0 n p q e).1
  have hF0ne : ∀ k : KR n, F0 p q e (k : GR n) ≠ 0 := fun k => (hAF0 n p q e).2 k k.2
  have hw : Continuous fun k : KR n => (F0 p q e (k : GR n))⁻¹ := (hF0.comp continuous_subtype_val).inv₀ hF0ne
  have hF01 : F0 (n := n) p q e 1 = 1 := by
    have h := ((hMult n p q e).1 1 1 (KR n).one_mem).1
    rw [mul_one] at h
    have hne : F0 (n := n) p q e 1 ≠ 0 := by simpa using hF0ne 1
    exact mul_left_cancel₀ hne (by rw [mul_one]; exact h.symm)
  have hRI : ∀ (z k2 : GR n), k2 ∈ KR n →
      (∫ k : KR n, (F0 p q e (k : GR n))⁻¹ * I 1 (g * ι ((k : GR n) * (z * k2))) ∂μ) =
        F0 p q e k2 * ∫ k : KR n, (F0 p q e (k : GR n))⁻¹ * I 1 (g * ι ((k : GR n) * z)) ∂μ := by
    intro z k2 hk2
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    have hk2' : InK (mR k2) := hk2
    have h1 : I 1 (g * ι ((k : GR n) * (z * k2))) = F0 p q e k2 * I 1 (g * ι ((k : GR n) * z)) := by
      rw [← mul_assoc, map_mul ι, ← mul_assoc g, hG.Ik 1 _ k2 hk2', hL.kvac k2 hk2', map_smul]
      rfl
    simp only [h1]
    ring
  have hRS : ∀ (z k2 : GR n), k2 ∈ KR n →
      (∫ k : KR n, (F0 p q e (k : GR n))⁻¹ * F0 p q e ((k : GR n) * (z * k2)) ∂μ) =
        F0 p q e k2 * ∫ k : KR n, (F0 p q e (k : GR n))⁻¹ * F0 p q e ((k : GR n) * z) ∂μ := by
    intro z k2 hk2
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    simp only
    rw [← mul_assoc, ((hMult n p q e).1 _ k2 hk2).1]
    ring
  have key : ∀ (k1 : GR n), k1 ∈ KR n → ∀ (X : Fin n → ℝ) (a : ℝ → GR n), (∀ s, IsDil X s (a s)) →
      (∫ k : KR n, (F0 p q e (k : GR n))⁻¹ * I 1 (g * ι ((k : GR n) * (k1 * a 1))) ∂μ) =
        I 1 g * ∫ k : KR n, (F0 p q e (k : GR n))⁻¹ * F0 p q e ((k : GR n) * (k1 * a 1)) ∂μ := by
    intro k1 hk1 X a ha
    obtain ⟨U, F, hUo, hUR, hFc, hF⟩ := hG.Idil g X a ha
    have hmc : Continuous fun k : KR n => (k : GR n) * k1 := continuous_subtype_val.mul continuous_const
    obtain ⟨V, hVo, hVR, hVc, hVd⟩ := hAV n p q e X _ (hKc.image hmc)
    have hKm : ∀ k : KR n, (k : GR n) * k1 ∈ KR n := fun k => (KR n).mul_mem k.2 hk1
    have hSm : ∀ k : KR n, (k : GR n) * k1 ∈ (fun k : KR n => (k : GR n) * k1) '' univ :=
      fun k => mem_image_of_mem _ (mem_univ _)
    have h0U : (0 : ℂ) ∈ U := by simpa using hUR 0
    have h0V : (0 : ℂ) ∈ V := by simpa using hVR 0
    set Q : PX m n := (dil c X ^ 0) 1 with hQ0
    let Gk : KR n → ℂ → ℂ := fun k z => (F0 p q e (k : GR n))⁻¹ *
      (F ((k : GR n) * k1) z - I 1 g * holomorphicSectionExtension p q e X ((k : GR n) * k1) z)
    have hpm : Continuous fun w : KR n × ℂ => ((w.1 : GR n) * k1, w.2) :=
      (hmc.comp continuous_fst).prodMk continuous_snd
    have hc1 : ContinuousOn (fun w : KR n × ℂ => F ((w.1 : GR n) * k1) w.2) (univ ×ˢ (U ∩ V)) :=
      ContinuousOn.comp (f := fun w : KR n × ℂ => ((w.1 : GR n) * k1, w.2)) (g := fun y : GR n × ℂ => F y.1 y.2)
        hFc hpm.continuousOn (fun w hw' => ⟨mem_univ _, hw'.2.1⟩)
    have hc2 : ContinuousOn (fun w : KR n × ℂ => holomorphicSectionExtension p q e X ((w.1 : GR n) * k1) w.2) (univ ×ˢ (U ∩ V)) :=
      ContinuousOn.comp (f := fun w : KR n × ℂ => ((w.1 : GR n) * k1, w.2))
        (g := fun y : GR n × ℂ => holomorphicSectionExtension p q e X y.1 y.2) hVc hpm.continuousOn (fun w hw' => ⟨hSm w.1, hw'.2.2⟩)
    have hGc : ContinuousOn (fun w : KR n × ℂ => Gk w.1 w.2) (univ ×ˢ (U ∩ V)) :=
      ((hw.comp continuous_fst).continuousOn).mul (hc1.sub (continuousOn_const.mul hc2))
    have hGd : ∀ k ∈ (univ : Set (KR n)), DifferentiableOn ℂ (Gk k) (U ∩ V) := by
      intro k _
      refine DifferentiableOn.const_mul (DifferentiableOn.sub ?_ (DifferentiableOn.const_mul ?_ _)) _
      · exact ((hF _).1).mono inter_subset_left
      · exact (hVd _ (hSm k)).mono inter_subset_right
    obtain ⟨hφd, hφD⟩ := hHP (KR n) μ univ hKc (by simp) (U ∩ V) Gk (hUo.inter hVo) hGc hGd
    have hder : ∀ r : ℕ, iteratedDeriv r (fun z => ∫ k, Gk k z ∂μ) 0 = 0 := by
      intro r
      rw [hφD 0 ⟨h0U, h0V⟩ r]
      set Qr : PX m n := (dil c X ^ r) 1 with hQr
      obtain ⟨W, hWf, hQW, hWst, hWc⟩ := hL.kfin Qr
      haveI := hWf
      have hvW : ∀ k : KR n, ρ ((k : GR n) * k1) Qr ∈ W := fun k => hWst _ (hKm k) Qr hQW
      have hvc : ∀ l : PX m n →ₗ[ℂ] ℂ, Continuous fun k : KR n => l (ρ ((k : GR n) * k1) Qr) := fun l =>
        (hWc Qr hQW l).comp_continuous hmc (fun k => hKm k)
      obtain ⟨Φ, hΦ⟩ := finInt μ hKc W (fun k : KR n => ρ ((k : GR n) * k1) Qr) hvW hvc _ hw

      have hval : ∀ k : KR n, iteratedDeriv r (Gk k) 0 = (F0 p q e (k : GR n))⁻¹ *
          (I (ρ ((k : GR n) * k1) Qr) g - I 1 g * sL (ρ ((k : GR n) * k1) Qr) 1) := by
        intro k
        have hcF : ContDiffAt ℂ r (F ((k : GR n) * k1)) 0 :=
          ((hF _).1.contDiffOn hUo).contDiffAt (hUo.mem_nhds h0U)
        have hcG : ContDiffAt ℂ r (fun z => I 1 g * holomorphicSectionExtension p q e X ((k : GR n) * k1) z) 0 :=
          contDiffAt_const.mul (((hVd _ (hSm k)).contDiffOn hVo).contDiffAt (hVo.mem_nhds h0V))
        have e1 : iteratedDeriv r (Gk k) 0 = (F0 p q e (k : GR n))⁻¹ *
            iteratedDeriv r (fun z => F ((k : GR n) * k1) z - I 1 g * holomorphicSectionExtension p q e X ((k : GR n) * k1) z) 0 := by
          simp only [Gk]
          rw [iteratedDeriv_const_mul_field]
        have e0 : (fun z => F ((k : GR n) * k1) z - I 1 g * holomorphicSectionExtension p q e X ((k : GR n) * k1) z) =
            F ((k : GR n) * k1) - fun z => I 1 g * holomorphicSectionExtension p q e X ((k : GR n) * k1) z := rfl
        rw [e1, e0, iteratedDeriv_sub hcF hcG]
        simp only [iteratedDeriv_const_mul_field]
        rw [(hF _).2.2 r, hG.Ik Qr g _ (hKm k)]
        have e2 : iteratedDeriv r (holomorphicSectionExtension p q e X ((k : GR n) * k1)) 0 = sL (ρ ((k : GR n) * k1) Qr) 1 := by
          have h3 := hCrc (holomorphicSectionExtension p q e X ((k : GR n) * k1)) V hVo hVR (hVd _ (hSm k)) r 0
          simp only [Complex.ofReal_zero] at h3
          rw [← h3]
          have h4 : (fun t : ℝ => holomorphicSectionExtension p q e X ((k : GR n) * k1) t) = fun s => F0 p q e ((k : GR n) * k1 * a s) :=
            funext fun s => hAF0c n p q e X a ha _ s
          rw [h4, (hD m n ε c t p q e sL ρ hL X a ha _ r).2]
          rw [← hL.kact Qr 1 _ (hKm k), one_mul]
        rw [e2]
      let lg : PX m n →ₗ[ℂ] ℂ := (LinearMap.proj g).comp I
      let ly : GR n → PX m n →ₗ[ℂ] ℂ := fun y' => (LinearMap.proj y').comp sL
      have hlg : ∀ P, lg P = I P g := fun P => rfl
      have hly : ∀ y' P, ly y' P = sL P y' := fun y' P => rfl
      have hcv : ∀ l : PX m n →ₗ[ℂ] ℂ, Continuous fun k : KR n => (F0 p q e (k : GR n))⁻¹ * l (ρ ((k : GR n) * k1) Qr) :=
        fun l => hw.mul (hvc l)

      set D : ℂ := iteratedDeriv r (fun s : ℝ => ∫ k : KR n, (F0 p q e (k : GR n))⁻¹ *
        F0 p q e ((k : GR n) * (k1 * a s)) ∂μ) 0 with hDdef
      have hsL : ∀ y' : GR n, sL Φ y' = F0 p q e y' * D := by
        intro y'
        have hm' : Continuous fun k : KR n => y' * ((k : GR n) * k1) := continuous_const.mul hmc
        obtain ⟨V', hV'o, hV'R, hV'c, hV'd⟩ := hAV n p q e X _ (hKc.image hm')
        have hSm' : ∀ k : KR n, y' * ((k : GR n) * k1) ∈ (fun k : KR n => y' * ((k : GR n) * k1)) '' univ :=
          fun k => mem_image_of_mem _ (mem_univ _)
        have h0V' : (0 : ℂ) ∈ V' := by simpa using hV'R 0
        let Gk' : KR n → ℂ → ℂ := fun k z => (F0 p q e (k : GR n))⁻¹ * holomorphicSectionExtension p q e X (y' * ((k : GR n) * k1)) z
        have hpm' : Continuous fun w : KR n × ℂ => (y' * ((w.1 : GR n) * k1), w.2) :=
          (hm'.comp continuous_fst).prodMk continuous_snd
        have hc3 : ContinuousOn (fun w : KR n × ℂ => holomorphicSectionExtension p q e X (y' * ((w.1 : GR n) * k1)) w.2) (univ ×ˢ V') :=
          ContinuousOn.comp (f := fun w : KR n × ℂ => (y' * ((w.1 : GR n) * k1), w.2))
            (g := fun y : GR n × ℂ => holomorphicSectionExtension p q e X y.1 y.2) hV'c hpm'.continuousOn (fun w hw' => ⟨hSm' w.1, hw'.2⟩)
        have hGc' : ContinuousOn (fun w : KR n × ℂ => Gk' w.1 w.2) (univ ×ˢ V') :=
          ((hw.comp continuous_fst).continuousOn).mul hc3
        have hGd' : ∀ k ∈ (univ : Set (KR n)), DifferentiableOn ℂ (Gk' k) V' := fun k _ =>
          (hV'd _ (hSm' k)).const_mul _
        obtain ⟨hψd, hψD⟩ := hHP (KR n) μ univ hKc (by simp) V' Gk' hV'o hGc' hGd'
        have step1 : sL Φ y' = ∫ k : KR n, (F0 p q e (k : GR n))⁻¹ *
            iteratedDeriv r (holomorphicSectionExtension p q e X (y' * ((k : GR n) * k1))) 0 ∂μ := by
          rw [← hly, hΦ (ly y')]
          refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
          simp only [hly]
          rw [← hL.kact Qr y' _ (hKm k), ← (hD m n ε c t p q e sL ρ hL X a ha _ r).2]
          have h3 := hCrc (holomorphicSectionExtension p q e X (y' * ((k : GR n) * k1))) V' hV'o hV'R (hV'd _ (hSm' k)) r 0
          simp only [Complex.ofReal_zero] at h3
          rw [← h3]
          congr 2
          funext s
          exact (hAF0c n p q e X a ha _ s).symm
        have step2 : (∫ k : KR n, (F0 p q e (k : GR n))⁻¹ *
            iteratedDeriv r (holomorphicSectionExtension p q e X (y' * ((k : GR n) * k1))) 0 ∂μ) =
            iteratedDeriv r (fun z => ∫ k, Gk' k z ∂μ) 0 := by
          rw [hψD 0 h0V' r]
          refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
          simp only [Gk', iteratedDeriv_const_mul_field]
        have step3 : iteratedDeriv r (fun z => ∫ k, Gk' k z ∂μ) 0 =
            iteratedDeriv r (fun t : ℝ => ∫ k, Gk' k t ∂μ) 0 := by
          have h3 := hCrc _ V' hV'o hV'R hψd r 0
          simp only [Complex.ofReal_zero] at h3
          exact h3.symm
        have step4 : (fun t : ℝ => ∫ k, Gk' k t ∂μ) = fun t : ℝ => F0 p q e y' *
            ∫ k : KR n, (F0 p q e (k : GR n))⁻¹ * F0 p q e ((k : GR n) * (k1 * a t)) ∂μ := by
          funext t
          rw [← hSph n p q e μ y' (k1 * a t)]
          refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
          simp only [Gk']
          rw [hAF0c n p q e X a ha _ t]
          simp only [mul_assoc]
        rw [step1, step2, step3, step4, iteratedDeriv_const_mul_field]
      have hν : sL Φ 1 = D := by rw [hsL 1, hF01, one_mul]
      have hnull : NullSec ε c (Φ - D • 1) := by
        refine (hSZ m n ε c t p q e sL ρ hL (Φ - D • 1)).mpr fun y' => ?_
        rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsL y', hL.vac y']
        ring
      have hLC' := hLC m n ε c hL.cpos lg (fun a b P => hG.Iinv g a b P) _ hnull
      rw [map_sub, map_smul, smul_eq_mul, hlg, hlg] at hLC'
      have hint1 := integrable_of_cpt μ hKc (hcv lg)
      have hint2 := integrable_of_cpt μ hKc (hcv (ly 1))
      calc (∫ k : KR n, iteratedDeriv r (Gk k) 0 ∂μ)
          = ∫ k : KR n, ((F0 p q e (k : GR n))⁻¹ * lg (ρ ((k : GR n) * k1) Qr) -
              I 1 g * ((F0 p q e (k : GR n))⁻¹ * ly 1 (ρ ((k : GR n) * k1) Qr))) ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
            dsimp only
            rw [hval k, hlg, hly]
            ring
        _ = lg Φ - I 1 g * ly 1 Φ := by
            rw [integral_sub hint1 (hint2.const_mul _), integral_const_mul, hΦ lg, hΦ (ly 1)]
        _ = 0 := by
            rw [hlg, hly, hν]
            linear_combination hLC'
    have hz := hCzero (fun z => ∫ k, Gk k z ∂μ) (U ∩ V) (hUo.inter hVo) (fun s => ⟨hUR s, hVR s⟩) hφd hder 1
    have hcI : Continuous fun k : KR n => (F0 p q e (k : GR n))⁻¹ * I 1 (g * ι ((k : GR n) * (k1 * a 1))) :=
      hw.mul (hG.Icont.comp (continuous_const.mul (hG.ιcont.comp (continuous_subtype_val.mul continuous_const))))
    have hcS : Continuous fun k : KR n => (F0 p q e (k : GR n))⁻¹ * F0 p q e ((k : GR n) * (k1 * a 1)) :=
      hw.mul (hF0.comp (continuous_subtype_val.mul continuous_const))
    have hz' : (∫ k : KR n, ((F0 p q e (k : GR n))⁻¹ * I 1 (g * ι ((k : GR n) * (k1 * a 1))) -
        I 1 g * ((F0 p q e (k : GR n))⁻¹ * F0 p q e ((k : GR n) * (k1 * a 1)))) ∂μ) = 0 := by
      rw [← hz]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      simp only [Gk]
      rw [(hF _).2.1 1, hAF0c n p q e X a ha _ 1]
      simp only [mul_assoc]
      ring
    rw [integral_sub (integrable_of_cpt μ hKc hcI) ((integrable_of_cpt μ hKc hcS).const_mul _),
      integral_const_mul] at hz'
    exact sub_eq_zero.mp hz'
  obtain ⟨k1, k2, a1, X, hk1, hk2, hda1, rfl⟩ := hKAK n y
  obtain ⟨a, ha⟩ := hAdil n X
  have ha1 : a1 = a 1 := hAuniq n X 1 a1 (a 1) hda1 (ha 1)
  subst ha1
  rw [hRI _ k2 hk2, hRS _ k2 hk2, key k1 hk1 X a ha]
  ring
end PositivityTheory.Rg.Sw.AbsSt
