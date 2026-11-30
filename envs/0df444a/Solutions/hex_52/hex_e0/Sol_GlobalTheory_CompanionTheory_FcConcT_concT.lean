-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.concT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:11:17.181196+00:00
-- url     : https://prove2.me/submissions/d8aeea70-b069-41b3-9af1-39e4cf09480d

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
import Theorems.hex_34.hex_2f.Thm_GlobalTheory_CompanionTheory_FcConcT_twice
import Theorems.hex_3a.hex_28.Thm_GlobalTheory_CompanionTheory_FcConcT_symB
import Theorems.hex_41.hex_e3.Thm_GlobalTheory_CompanionTheory_FcConcT_coerB
import Theorems.hex_91.hex_31.Thm_GlobalTheory_CompanionTheory_FcConcT_inverse_of_dense
import Theorems.hex_49.hex_e6.Thm_GlobalTheory_CompanionTheory_FcConcT_sob_memLp
import Theorems.hex_20.hex_d7.Thm_GlobalTheory_CompanionTheory_FcConcT_cls_om
import Theorems.hex_c0.hex_95.Thm_GlobalTheory_CompanionTheory_FcConcT_sym_cls
import Theorems.hex_71.hex_fb.Thm_GlobalTheory_CompanionTheory_FcConcT_msob_rep
import Theorems.hex_d5.hex_a1.Thm_GlobalTheory_CompanionTheory_FcConcT_exists_Om
import Theorems.hex_8c.hex_0a.Thm_GlobalTheory_CompanionTheory_FcConcT_exists_Dm
import Theorems.hex_68.hex_84.Thm_GlobalTheory_CompanionTheory_FcConcT_cpt_transl
import Theorems.hex_28.hex_1b.Thm_GlobalTheory_CompanionTheory_FcConcT_sob_transl
import Theorems.hex_6d.hex_c4.Thm_GlobalTheory_CompanionTheory_FcConcT_rR_norm
import Theorems.hex_8e.hex_97.Thm_GlobalTheory_CompanionTheory_FcConcT_rR_mul_inv
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_42.hex_66.Thm_GlobalTheory_CompanionTheory_FcCls_cls_congr
import Theorems.hex_6d.hex_64.Thm_GlobalTheory_CompanionTheory_FcCls_rR_cls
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
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.FcConcT
theorem _root_.solution : ConcT := by
  intro n _ _ μ _ V _ _ _ hLg hU hR hS hPS hFr hCF hOps hCpt hOm hIbp hDn
  have hDn' := hDn n μ V hLg
  have inM : ∀ f : Mat n → V, Sob μ f → cls μ f ∈ Msob μ V :=
    fun f h => Submodule.subset_span ⟨f, h, rfl⟩
  have sob : ∀ f : Mat n → V, ContDiffOn ℝ ∞ f (GLs n) → Cpt f → Sob μ f :=
    fun f hc hp => (hCpt n μ V hLg hR f hc hp).1
  refine ⟨fun x hx => msob_rep hLg hU hR hOps hCpt hx, ?_⟩
  obtain ⟨Ω, hΩ⟩ := exists_Om (μ := μ) (V := V) hLg hU hR hOps hCpt hOm
  obtain ⟨D, hD⟩ := exists_Dm (μ := μ) (V := V) hLg hU hR hOps hCpt
  have hDM : D ≤ Msob μ V := by
    intro x hx
    obtain ⟨f, hc, hp, rfl⟩ := (hD x).1 hx
    exact inM f (sob f hc hp)
  have hDense : Dense (D : Set (Lp V 2 μ)) := by
    refine hDn'.mono fun x hx => (hD x).2 hx
  have hDenseM : Dense (Msob μ V : Set (Lp V 2 μ)) := hDense.mono hDM
  have rep : ∀ x : Msob μ V, ∃ f, Sob μ f ∧ ∃ hf : cls μ f ∈ Msob μ V, x = ⟨cls μ f, hf⟩ := by
    intro x
    obtain ⟨f, hf, e⟩ := msob_rep hLg hU hR hOps hCpt x.2
    exact ⟨f, hf, inM f hf, Subtype.ext e.symm⟩
  have hsym : ∀ x y : Msob μ V, ⟪(Ω x : Lp V 2 μ), y⟫_ℂ = ⟪(x : Lp V 2 μ), Ω y⟫_ℂ := by
    intro x y
    obtain ⟨f, hf, hm, rfl⟩ := rep x
    obtain ⟨f', hf', hm', rfl⟩ := rep y
    rw [hΩ f hm hf, hΩ f' hm' hf']
    exact sym_cls hLg hU hR hOps hOm hIbp hf hf'

  have hRΩ : ∀ (h : G n) (x : Msob μ V), ∃ v : Msob μ V, (v : Lp V 2 μ) = rR μ V h x ∧
      (Ω v : Lp V 2 μ) = rR μ V h (Ω x) := by
    intro h x
    obtain ⟨f, hf, hm, rfl⟩ := rep x
    obtain ⟨hs, ho⟩ := sob_transl hLg hU hR hOps h hf
    refine ⟨⟨cls μ (fun y => f (y * h.val)), inM _ hs⟩, (rR_cls μ hU h (sob_memLp hf)).symm, ?_⟩
    rw [hΩ _ _ hs, hΩ f hm hf, rR_cls μ hU h (sob_memLp (hOps n μ V hLg hU hR f hf).1)]
    exact cls_congr μ ho
  let A : D →ₗ[ℂ] Lp V 2 μ :=
    (Msob μ V).subtype ∘ₗ (LinearMap.id + Ω ∘ₗ Ω) ∘ₗ Submodule.inclusion hDM
  have hA : ∀ d : D, A d = (d : Lp V 2 μ) + (Ω (Ω ⟨d, hDM d.2⟩) : Lp V 2 μ) := fun d => rfl
  have hAs : ∀ x y : D, ⟪A x, (y : Lp V 2 μ)⟫_ℂ = ⟪(x : Lp V 2 μ), A y⟫_ℂ :=
    fun x y => symB (Msob μ V) Ω hsym ⟨x, hDM x.2⟩ ⟨y, hDM y.2⟩
  have hAc : ∀ x : D, ‖(x : Lp V 2 μ)‖ ^ 2 ≤ (⟪A x, (x : Lp V 2 μ)⟫_ℂ).re := by
    intro x
    have e := coerB (Msob μ V) Ω hsym ⟨x, hDM x.2⟩
    have e' : ‖(x : Lp V 2 μ)‖ ^ 2 + ‖(Ω ⟨x, hDM x.2⟩ : Lp V 2 μ)‖ ^ 2 =
        (⟪A x, (x : Lp V 2 μ)⟫_ℂ).re := e
    have := sq_nonneg ‖(Ω ⟨x, hDM x.2⟩ : Lp V 2 μ)‖
    linarith
  obtain ⟨T, hTs, -, hTD, hTU⟩ := hFr (Lp V 2 μ) D A hAs hAc

  have hkeep : ∀ (h : G n) (x : D), ∃ y : D, (y : Lp V 2 μ) = rR μ V h x ∧ A y = rR μ V h (A x) := by
    intro h x
    obtain ⟨f, hc, hp, e⟩ := (hD x).1 x.2
    have hf := sob f hc hp
    have hy : rR μ V h x ∈ D := by
      refine (hD _).2 ⟨fun y => f (y * h.val), (sob_transl hLg hU hR hOps h hf).1.1,
        cpt_transl hLg h hp, ?_⟩
      rw [← e, rR_cls μ hU h (sob_memLp hf)]
    obtain ⟨v, hv, hv2⟩ := twice (Msob μ V) Ω (rR μ V h) (hRΩ h) ⟨x, hDM x.2⟩
    refine ⟨⟨rR μ V h x, hy⟩, rfl, ?_⟩
    have hvv : (⟨rR μ V h x, hDM hy⟩ : Msob μ V) = v := Subtype.ext hv.symm
    rw [hA, hA, map_add, ← hv2]
    change rR μ V h x + (Ω (Ω ⟨rR μ V h x, hDM hy⟩) : Lp V 2 μ) = _
    rw [hvv]
  have hcomm : ∀ h : G n, T * rR μ V h = rR μ V h * T := by
    intro h
    have hinv1 : ∀ x, rR μ V h (rR μ V h⁻¹ x) = x := rR_mul_inv hLg hU hR hOps hCpt hDn' h
    have hinv2 : ∀ x, rR μ V h⁻¹ (rR μ V h x) = x := by
      intro x
      have := rR_mul_inv hLg hU hR hOps hCpt hDn' h⁻¹ x
      rwa [inv_inv] at this
    have h1 : ContinuousLinearMap.adjoint (rR μ V h) * rR μ V h = 1 :=
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (rR μ V h)).1 (rR_norm hU h)
    have hadj : ContinuousLinearMap.adjoint (rR μ V h) = rR μ V h⁻¹ := by
      ext1 x
      have := congrArg (fun S : Lp V 2 μ →L[ℂ] Lp V 2 μ => S (rR μ V h⁻¹ x)) h1
      simp only [ContinuousLinearMap.mul_apply, hinv1, ContinuousLinearMap.one_apply] at this
      exact this
    have h2 : rR μ V h * ContinuousLinearMap.adjoint (rR μ V h) = 1 := by
      rw [hadj]
      ext1 x
      exact hinv1 x
    refine (hTU (rR μ V h) h1 h2 (hkeep h) ?_).symm
    rw [hadj]
    exact hkeep h⁻¹

  have hTM : ∀ x : Msob μ V, ∃ v : Msob μ V, (v : Lp V 2 μ) = T x ∧ (Ω v : Lp V 2 μ) = T (Ω x) := by
    intro x
    obtain ⟨f, hf, hm, rfl⟩ := rep x
    obtain ⟨f', hf', e, ew⟩ := hPS n μ V T hLg hU hR hS hcomm f hf
    refine ⟨⟨cls μ f', inM f' hf'⟩, e, ?_⟩
    rw [hΩ f' _ hf', hΩ f hm hf, cls_om hOm hf', cls_om hOm hf, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_sub, ew, ew]
  obtain ⟨h1, h2⟩ := inverse_of_dense (Msob μ V) Ω D hDM hDense hsym T hTs
    (fun d => hTD d) hTM
  exact ⟨Ω, T, hDenseM, hsym, h1, h2, hΩ⟩
end GlobalTheory.CompanionTheory.FcConcT
