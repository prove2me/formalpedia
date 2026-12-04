-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QuotUnfold.quotIntegral_unfold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:35:12.986157+00:00
-- url     : https://prove2.me/submissions/b2a4d53f-c4c7-4b41-95a8-5f26cca2653a

import Mathlib
import Definitions.hex_86.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_InvTransposeGLInvTransposeGL
import Definitions.hex_a1.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralNonnegNormaliserEq
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Theorems.hex_cf.hex_a2.Thm_GlobalTheory_CompanionTheory_QuotUnfold_exists_strict_domain
import Theorems.hex_78.hex_d3.Thm_GlobalTheory_CompanionTheory_QuotUnfold_count_isInvInvariant
import Theorems.hex_5d.hex_8e.Thm_GlobalTheory_CompanionTheory_QuotUnfold_tsum_enorm_eq
import Theorems.hex_b8.hex_6f.Thm_GlobalTheory_CompanionTheory_QuotUnfold_tsum_complex_eq
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_0a.hex_30.Thm_GlobalTheory_CompanionTheory_QuotNorm_quotIntegral_eq
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Pointwise
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QuotUnfold
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Γ Γ₀ : Subgroup G} [Countable Γ] [DiscreteTopology Γ₀]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ] {Fd : Set G} {F : G → ℂ}
namespace GlobalTheory.CompanionTheory.QuotUnfold
theorem _root_.solution (hle : Γ₀ ≤ Γ) (hFd : IsFundamentalDomain Γ Fd μ) (hF : Measurable F)
    (hFH : ∀ h ∈ Γ₀, ∀ g, F (h * g) = F g)
    (hint : ∫⁻ x in Fd, ∑' q : Γ ⧸ Γ₀.subgroupOf Γ, ‖F (((q.out : Γ) : G)⁻¹ * x)‖ₑ ∂μ ≠ ∞) :
    quotIntegral μ Γ₀ Measure.count F =
      ∫ x in Fd, ∑' q : Γ ⧸ Γ₀.subgroupOf Γ, F (((q.out : Γ) : G)⁻¹ * x) ∂μ := by
  classical
  haveI : Countable (Γ ⧸ Γ₀.subgroupOf Γ) :=
    Function.Surjective.countable (f := (QuotientGroup.mk : Γ → _)) QuotientGroup.mk_surjective
  haveI : Countable Γ₀ := (Subgroup.inclusion_injective hle).countable
  haveI : MeasurableSingletonClass Γ₀ := ⟨fun h => (isOpen_discrete ({h} : Set Γ₀)).measurableSet⟩
  haveI := count_isInvInvariant Γ₀
  obtain ⟨D, hDm, hD⟩ := exists_strict_domain Γ₀
  have hρ : IsQuotNormaliser Γ₀ Measure.count (D.indicator (1 : G → ℝ≥0∞)) := by
    refine ⟨measurable_one.indicator hDm, fun g => ?_⟩
    rw [lintegral_count]
    obtain ⟨h₀, h₁, hu⟩ := hD g
    rw [tsum_eq_single h₀ (fun h hh => indicator_of_notMem (fun hm => hh (hu h hm)) _),
      indicator_of_mem h₁]
    rfl
  rw [GlobalTheory.CompanionTheory.QuotNorm.quotIntegral_eq hF hFH hρ]
  have hfe : (fun g => F g * (((D.indicator (1 : G → ℝ≥0∞)) g).toReal : ℂ)) = D.indicator F := by
    funext g
    by_cases hg : g ∈ D <;> simp [hg]
  rw [hfe]
  have hfm : Measurable (D.indicator F) := hF.indicator hDm
  have hne : ∀ x, ‖D.indicator F x‖ₑ = D.indicator (fun g => ‖F g‖ₑ) x := by
    intro x
    by_cases hx : x ∈ D <;> simp [hx]
  have hFe : ∀ h ∈ Γ₀, ∀ g, ‖F (h * g)‖ₑ = ‖F g‖ₑ := fun h hh g => by rw [hFH h hh g]
  have hmγ : ∀ γ : Γ, Measurable fun x => D.indicator F ((γ : G) * x) := fun γ =>
    hfm.comp (measurable_const_mul _)
  have hl0 : ∫⁻ x, ‖D.indicator F x‖ₑ ∂μ = ∑' γ : Γ, ∫⁻ x in Fd, ‖D.indicator F ((γ : G) * x)‖ₑ ∂μ :=
    hFd.lintegral_eq_tsum'' (fun x => ‖D.indicator F x‖ₑ)
  have hl : ∫⁻ x, ‖D.indicator F x‖ₑ ∂μ =
      ∫⁻ x in Fd, ∑' q : Γ ⧸ Γ₀.subgroupOf Γ, ‖F (((q.out : Γ) : G)⁻¹ * x)‖ₑ ∂μ := by
    rw [hl0, ← lintegral_tsum fun γ => (hmγ γ).enorm.aemeasurable]
    refine lintegral_congr fun x => ?_
    simp only [hne]
    exact tsum_enorm_eq hle hD (fun g => ‖F g‖ₑ) hFe x
  have hfi : Integrable (D.indicator F) μ :=
    ⟨hfm.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_enorm, hl]
      exact lt_top_iff_ne_top.2 hint⟩
  have hsum : ∑' γ : Γ, ∫⁻ x in Fd, ‖D.indicator F ((γ : G) * x)‖ₑ ∂μ ≠ ∞ := by
    rw [← hl0, hl]
    exact hint
  have key : ∫ x, D.indicator F x ∂μ = ∫ x in Fd, ∑' γ : Γ, D.indicator F ((γ : G) * x) ∂μ := by
    rw [integral_tsum (fun γ => (hmγ γ).aestronglyMeasurable) hsum, hFd.integral_eq_tsum'' _ hfi]
    rfl
  rw [key]
  refine integral_congr_ae ?_
  have hmq : Measurable fun x => ∑' q : Γ ⧸ Γ₀.subgroupOf Γ, ‖F (((q.out : Γ) : G)⁻¹ * x)‖ₑ :=
    Measurable.ennreal_tsum fun q => (hF.comp (measurable_const_mul _)).enorm
  filter_upwards [ae_lt_top hmq hint] with x hx
  refine tsum_complex_eq hle hD F hFH x ?_
  have h2 : ∑' γ : Γ, ‖D.indicator F ((γ : G) * x)‖ₑ ≠ ∞ := by
    simp only [hne]
    rw [tsum_enorm_eq hle hD (fun g => ‖F g‖ₑ) hFe x]
    exact hx.ne
  exact Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 h2)
end GlobalTheory.CompanionTheory.QuotUnfold
