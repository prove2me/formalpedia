-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.Proj.projOp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:33:30.774788+00:00
-- url     : https://prove2.me/submissions/3a5c8bbd-0119-4c3d-be09-369938b380f0

import Mathlib
import Definitions.hex_04.hex_6b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjSt
import Definitions.hex_ba.hex_8a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecondUnitaryBlockOfPair
import Definitions.hex_fd.hex_59.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RepKerP
import Definitions.hex_96.hex_9a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ProjOpOf
import Theorems.hex_62.hex_7c.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_kE_mem
import Theorems.hex_c4.hex_6b.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_mR_kE
import Theorems.hex_d3.hex_39.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_mR_inj
import Theorems.hex_47.hex_30.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_mR_mul
import Theorems.hex_39.hex_ee.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_kE_mul
import Theorems.hex_79.hex_fb.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_continuous_mR
import Theorems.hex_07.hex_85.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_continuous_kE
import Theorems.hex_d1.hex_3b.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_continuous_second_cayley_block_map
import Theorems.hex_c5.hex_2d.Thm_PositivityTheory_Rg_Sw_AbsSt_Proj_lower_left_block_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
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
open MeasureTheory Matrix Set Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Proj
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt.Proj
theorem _root_.solution (hK : KIso) (hR : RepKer) (hI : Iwa) (hM : Mult) : ProjOp := by
  intro m n ε c t p q e sL ρ hL _ _ W hW hWinv
  letI : MeasurableSpace (unitaryGroup (Fin n) ℂ) := borel _
  haveI : BorelSpace (unitaryGroup (Fin n) ℂ) := ⟨rfl⟩
  let μ : Measure (unitaryGroup (Fin n) ℂ) := Measure.haar
  let L : PX m n →ₗ[ℂ] (unitaryGroup (Fin n) ℂ → ℂ) :=
    LinearMap.funLeft ℂ ℂ (fun c : unitaryGroup (Fin n) ℂ => kE hK 1 c) ∘ₗ sL
  have hLapp : ∀ (P : PX m n) (c : unitaryGroup (Fin n) ℂ), L P c = sL P (kE hK 1 c) :=
    fun _ _ => rfl
  have hVfin : FiniteDimensional ℂ (W.map L) := inferInstance
  have hupK : ∀ a : unitaryGroup (Fin n) ℂ, toBlocks₂₁ (mR (kE hK a a)) = 0 := by
    intro a
    rw [mR_kE]
    exact (hK n).2.2.2.2.1 a.1
  have hVcont : ∀ φ ∈ W.map L, Continuous φ := by
    rintro φ ⟨P, -, rfl⟩
    show Continuous fun c => sL P (kE hK 1 c)
    exact (hL.cont P).comp (continuous_kE hK 1)
  have hVinv : ∀ φ ∈ W.map L, ∀ a : unitaryGroup (Fin n) ℂ,
      (fun x : unitaryGroup (Fin n) ℂ => φ (a * x)) ∈ W.map L := by
    rintro φ ⟨P, hP, rfl⟩ a
    refine ⟨F0 p q e (kE hK a a) • ρ (kE hK a⁻¹ 1) P,
      W.smul_mem _ (hWinv _ (kE_mem hK a⁻¹ 1) P hP), ?_⟩
    funext x
    have hx : kE hK 1 (a * x) = kE hK a a * (kE hK 1 x * kE hK a⁻¹ 1) := by
      rw [kE_mul, kE_mul]
      simp
    show sL (F0 p q e (kE hK a a) • ρ (kE hK a⁻¹ 1) P) (kE hK 1 x) = sL P (kE hK 1 (a * x))
    rw [hx, hL.law _ _ _ (hupK a), hL.kact _ _ _ (kE_mem hK a⁻¹ 1), map_smul,
      Pi.smul_apply, smul_eq_mul]
  obtain ⟨κ0, hκ0c, hκ0img, hκ0fix⟩ := hR (unitaryGroup (Fin n) ℂ) μ (W.map L) hVfin hVcont hVinv
  have hu2mem : ∀ k : KR n, u2 (mR (k : GR n)) ∈ unitaryGroup (Fin n) ℂ :=
    fun k => ((hK n).2.2.2.2.2 (k : GR n) k.2).2.1
  let κ : KR n → ℂ := fun k => κ0 ⟨u2 (mR (k : GR n)), hu2mem k⟩
  let eK : unitaryGroup (Fin n) ℂ → KR n := fun v => ⟨kE hK 1 v, kE_mem hK 1 v⟩
  have heK : Continuous eK := (continuous_kE hK 1).subtype_mk _
  have hκe : ∀ v, κ (eK v) = κ0 v := by
    intro v
    show κ0 _ = κ0 v
    congr 1
    apply Subtype.ext
    show u2 (mR (kE hK 1 v)) = v.1
    rw [mR_kE]
    exact ((hK n).2.2.2.1 1 v.1).2
  have hκc : Continuous κ :=
    hκ0c.comp ((continuous_second_cayley_block_map.comp (continuous_mR.comp continuous_subtype_val)).subtype_mk _)
  have hint : ∀ g : KR n → ℂ, Continuous g →
      ∫ k, κ k * g k ∂(μ.map eK) = ∫ v, κ0 v * g (eK v) ∂μ := by
    intro g hg
    have hm : Continuous fun k => κ k * g k := hκc.mul hg
    rw [integral_map (f := fun k => κ k * g k) heK.measurable.aemeasurable hm.aestronglyMeasurable]
    simp only [hκe]
  have hdec : ∀ y : GR n, ∃ (p' : GR n) (c : unitaryGroup (Fin n) ℂ),
      toBlocks₂₁ (mR p') = 0 ∧ y = p' * kE hK 1 c := by
    intro y
    obtain ⟨p0, k0, hp0, hk0, rfl⟩ := hI n y
    obtain ⟨ha, hb, hk⟩ := (hK n).2.2.2.2.2 k0 hk0
    have hk0e : k0 = kE hK ⟨_, ha⟩ ⟨_, hb⟩ := mR_inj (by rw [mR_kE]; exact hk)
    refine ⟨p0 * kE hK ⟨_, ha⟩ ⟨_, ha⟩, (⟨_, ha⟩ : unitaryGroup (Fin n) ℂ)⁻¹ * ⟨_, hb⟩, ?_, ?_⟩
    · rw [mR_mul]
      exact lower_left_block_mul hp0 (hupK _)
    · rw [mul_assoc, kE_mul]
      simp only [mul_one, mul_inv_cancel_left]
      exact congrArg (p0 * ·) hk0e
  refine ⟨μ.map eK, κ, inferInstance, hκc, ?_, ?_⟩
  · intro Q hQ y
    obtain ⟨p', c, hp', rfl⟩ := hdec y
    rw [hint (fun k : KR n => sL Q (p' * kE hK 1 c * (k : GR n)))
      ((hL.cont Q).comp (continuous_const.mul continuous_subtype_val))]
    have h1 : ∀ v, κ0 v * sL Q (p' * kE hK 1 c * ((eK v : KR n) : GR n)) =
        F0 p q e p' * (κ0 v * L Q (c * v)) := by
      intro v
      show κ0 v * sL Q (p' * kE hK 1 c * kE hK 1 v) = F0 p q e p' * (κ0 v * sL Q (kE hK 1 (c * v)))
      rw [mul_assoc, kE_mul, one_mul, hL.law _ _ _ hp']
      ring
    simp only [h1]
    rw [integral_const_mul, hκ0fix (L Q) ⟨Q, hQ, rfl⟩ c, hL.law _ _ _ hp', hLapp]
  · intro w f hf hfeq
    obtain ⟨Q, hQ, hQeq⟩ := hκ0img (fun c => f (kE hK 1 c)) (hf.comp (continuous_kE hK 1))
    refine ⟨Q, hQ, fun y => ?_⟩
    obtain ⟨p', c, hp', rfl⟩ := hdec y
    rw [hint (fun k : KR n => f (p' * kE hK 1 c * (k : GR n)))
      (hf.comp (continuous_const.mul continuous_subtype_val))]
    have h2 : ∀ v, κ0 v * f (p' * kE hK 1 c * ((eK v : KR n) : GR n)) =
        ((hLoc p' : ℂ) ^ w * F0 p q e p') * (κ0 v * f (kE hK 1 (c * v))) := by
      intro v
      show κ0 v * f (p' * kE hK 1 c * kE hK 1 v) = _
      rw [mul_assoc, kE_mul, one_mul, hfeq _ _ hp']
      ring
    simp only [h2]
    have hc := congrFun hQeq c
    rw [integral_const_mul, ← hc, hLapp, hL.law _ _ _ hp',
      ((hM n p q e).1 p' (kE hK 1 c) (kE_mem hK 1 c)).2]
    ring
end PositivityTheory.Rg.Sw.AbsSt.Proj
