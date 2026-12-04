-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TwUnfold.unfold_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:51:18.323482+00:00
-- url     : https://prove2.me/submissions/e332b8ff-0ae3-4779-ba54-60657dc03ab2

import Mathlib
import Definitions.hex_8f.hex_67.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotIntegralZero
import Definitions.hex_e1.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralTsumEnormNeTop
import Definitions.hex_ce.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelNeTop
import Theorems.hex_fa.hex_d1.Thm_GlobalTheory_CompanionTheory_TwUnfold_twConj_map_mul
import Theorems.hex_22.hex_c4.Thm_GlobalTheory_CompanionTheory_TwUnfold_map_repR
import Theorems.hex_d9.hex_4a.Thm_GlobalTheory_CompanionTheory_TwUnfold_twConj_out
import Theorems.hex_48.hex_50.Thm_GlobalTheory_CompanionTheory_TwUnfold_orbPt_injective
import Theorems.hex_0f.hex_aa.Thm_GlobalTheory_CompanionTheory_TwUnfold_cls_mem_of_ne
import Theorems.hex_f6.hex_da.Thm_GlobalTheory_CompanionTheory_TwUnfold_kernel_decomp
import Theorems.hex_d1.hex_67.Thm_GlobalTheory_CompanionTheory_TwUnfold_lintegral_kernel_ne_top
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_03.hex_52.Thm_GlobalTheory_CompanionTheory_QuotUnfold_integrableOn_unfold
import Theorems.hex_8e.hex_8b.Thm_GlobalTheory_CompanionTheory_QuotUnfold_quotIntegral_unfold
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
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
open MeasureTheory Set Function PositivityTheory.Rg.Tf.Loc
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TwUnfold
variable {G R C : Type*} [Group G] [Group R]
  {ι : R →* G} {θ : Monoid.End G} {θR : Monoid.End R} {cls : R → C} {rep : C → R}
namespace GlobalTheory.CompanionTheory.TwUnfold
theorem _root_.solution [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Countable R] {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
    [IsFiniteMeasureOnCompacts μ] (hι : Injective ι) [DiscreteTopology ι.range] (hθ : ∀ r, ι (θR r) = θ (ι r))
    {Fd : Set G} (hFd : IsFundamentalDomain ι.range Fd μ)
    (hcls : ∀ c d, cls d = c ↔ TwConjugate θR (rep c) d) {H : C → Subgroup G}
    (hH : ∀ c g, g ∈ H c ↔ ∃ t, ι t = g ∧ twConj θR t (rep c) = rep c) {χ φ : G → ℂ} (hχm : Measurable χ)
    (hχb : ∀ x, ‖χ x‖ ≤ 1) (hχi : ∀ r x, χ (ι r * x) = χ x) {K : Set G} (hK : IsCompact K)
    (hχK : ∀ x, χ x ≠ 0 → ∃ r, ∃ k ∈ K, x = ι r * k) (hφm : ∀ d, Measurable fun x => φ (twConj θ x (ι d)))
    {B : ℝ} (hφb : ∀ g, ‖φ g‖ ≤ B)
    (hfin : ∀ L : Set G, IsCompact L → {d | ∃ x ∈ L, φ (twConj θ x (ι d)) ≠ 0}.Finite) :
    (support fun c => quotIntegral μ (H c) Measure.count fun x => χ x * φ (twConj θ x (ι (rep c)))).Finite ∧
      ∫ x in Fd, χ x * ∑ᶠ d : R, φ (twConj θ x (ι d)) ∂μ =
        ∑ᶠ c, quotIntegral μ (H c) Measure.count fun x => χ x * φ (twConj θ x (ι (rep c))) := by
  classical
  haveI : Countable ι.range := (Set.countable_range ι).to_subtype
  have hfinK := hfin K hK
  set T : Finset C := (hfinK.image cls).toFinset with hTdef
  have hT : ∀ (x : G) (d : R), χ x * φ (twConj θ x (ι d)) ≠ 0 → cls d ∈ T := fun x d h =>
    (hfinK.image cls).mem_toFinset.2 (cls_mem_of_ne hθ hcls hχK h)
  have hle : ∀ c, H c ≤ ι.range := fun c g hg => by
    obtain ⟨t, rfl, -⟩ := (hH c g).1 hg
    exact ⟨t, rfl⟩
  have hdisc : ∀ c, DiscreteTopology (H c) := fun c =>
    DiscreteTopology.of_subset (s := (ι.range : Set G)) inferInstance (hle c)
  have hFm : ∀ c, Measurable fun x => χ x * φ (twConj θ x (ι (rep c))) := fun c => hχm.mul (hφm _)
  have hFH : ∀ c, ∀ h ∈ H c, ∀ g, χ (h * g) * φ (twConj θ (h * g) (ι (rep c))) =
      χ g * φ (twConj θ g (ι (rep c))) := by
    intro c h hh g
    obtain ⟨t, rfl, ht⟩ := (hH c h).1 hh
    rw [hχi, twConj_map_mul ι θ θR hθ, ht]
  have hsing : ∀ x, {d | φ (twConj θ x (ι d)) ≠ 0}.Finite := fun x =>
    (hfin {x} isCompact_singleton).subset fun d hd => ⟨x, rfl, hd⟩
  have hΨ := lintegral_kernel_ne_top (μ := μ) hθ hFd hK hχb hχi hχK hφb hfinK
  have hint : ∀ c, ∫⁻ x in Fd, ∑' q : ι.range ⧸ (H c).subgroupOf ι.range,
      ‖χ ((q.out : G)⁻¹ * x) * φ (twConj θ ((q.out : G)⁻¹ * x) (ι (rep c)))‖ₑ ∂μ ≠ ∞ := by
    intro c
    refine ne_top_of_le_ne_top hΨ (lintegral_mono fun x => ?_)
    have e1 : ∀ q : ι.range ⧸ (H c).subgroupOf ι.range,
        ‖χ ((q.out : G)⁻¹ * x) * φ (twConj θ ((q.out : G)⁻¹ * x) (ι (rep c)))‖ₑ =
          (fun d => ‖χ x * φ (twConj θ x (ι d))‖ₑ) (orbPt ι θR (rep c) q) := by
      intro q
      simp only
      rw [twConj_out ι θ θR hθ, ← map_repR ι q, ← map_inv, hχi]
    simp_rw [e1]
    exact ENNReal.tsum_comp_le_tsum_of_injective (orbPt_injective (hH c)) _
  have hterm : ∀ c, (quotIntegral μ (H c) Measure.count fun x => χ x * φ (twConj θ x (ι (rep c)))) =
      ∫ x in Fd, ∑' q : ι.range ⧸ (H c).subgroupOf ι.range,
        χ ((q.out : G)⁻¹ * x) * φ (twConj θ ((q.out : G)⁻¹ * x) (ι (rep c))) ∂μ := fun c => by
    haveI := hdisc c
    exact GlobalTheory.CompanionTheory.QuotUnfold.quotIntegral_unfold (hle c) hFd (hFm c) (hFH c) (hint c)
  have hzero : ∀ c, c ∉ T → (quotIntegral μ (H c) Measure.count fun x => χ x * φ (twConj θ x (ι (rep c)))) = 0 := by
    intro c hc
    have : (fun x => χ x * φ (twConj θ x (ι (rep c)))) = fun _ => 0 := by
      funext x
      by_contra h
      refine hc ?_
      have := hT x (rep c) h
      rwa [((hcls c (rep c)).2 ⟨1, by simp [twConj]⟩)] at this
    rw [this]
    unfold quotIntegral
    split_ifs <;> simp
  have hsub : (support fun c => quotIntegral μ (H c) Measure.count fun x => χ x * φ (twConj θ x (ι (rep c)))) ⊆ T :=
    fun c hc => by
      by_contra h
      exact hc (hzero c h)
  refine ⟨T.finite_toSet.subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub]
  have hdec : ∀ x, χ x * ∑ᶠ d : R, φ (twConj θ x (ι d)) = ∑ c ∈ T, ∑' q : ι.range ⧸ (H c).subgroupOf ι.range,
      χ ((q.out : G)⁻¹ * x) * φ (twConj θ ((q.out : G)⁻¹ * x) (ι (rep c))) := fun x =>
    kernel_decomp hι hθ hcls hH hχi x (hsing x) T (hT x)
  simp_rw [hdec]
  rw [integral_finset_sum]
  · exact Finset.sum_congr rfl fun c _ => (hterm c).symm
  · intro c _
    haveI := hdisc c
    exact GlobalTheory.CompanionTheory.QuotUnfold.integrableOn_unfold (hFm c) (hint c)
end GlobalTheory.CompanionTheory.TwUnfold
