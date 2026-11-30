-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.coord_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:42:24.069698+00:00
-- url     : https://prove2.me/submissions/0d2980f4-091f-4492-a77d-b805dad7477f

import Mathlib
import Definitions.hex_23.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSC
import Definitions.hex_c9.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DoubleSumEqDotProduct
import Theorems.hex_7a.hex_e7.Thm_PI_UnitaryGroupMassFormula_CntFormula_pair_basis
import Theorems.hex_c3.hex_67.Thm_PI_UnitaryGroupMassFormula_CntFormula_form_fst
import Theorems.hex_6f.hex_70.Thm_PI_UnitaryGroupMassFormula_CntFormula_form_snd
import Theorems.hex_8b.hex_fa.Thm_PI_UnitaryGroupMassFormula_CntFormula_tau_zero
import Theorems.hex_5b.hex_24.Thm_PI_UnitaryGroupMassFormula_CntFormula_one_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fa.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_integral_split_count
import Theorems.hex_9f.hex_be.Thm_PI_UnitaryGroupMassFormula_CntFormula_latBasis_exists
import Theorems.hex_0a.hex_9b.Thm_PI_UnitaryGroupMassFormula_CntFormula_sig_add
import Theorems.hex_e2.hex_78.Thm_PI_UnitaryGroupMassFormula_CntFormula_sig_smul
import Theorems.hex_b5.hex_f8.Thm_PI_UnitaryGroupMassFormula_CntFormula_sig_tau
import Theorems.hex_c1.hex_78.Thm_PI_UnitaryGroupMassFormula_CntFormula_sig_zero
import Theorems.hex_29.hex_48.Thm_PI_UnitaryGroupMassFormula_CntFormula_tau_add
import Theorems.hex_83.hex_50.Thm_PI_UnitaryGroupMassFormula_CntFormula_tau_sig
import Theorems.hex_51.hex_99.Thm_PI_UnitaryGroupMassFormula_CntFormula_tau_smul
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
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel Matrix
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
namespace PI.UnitaryGroupMassFormula.CntFormula
theorem _root_.solution (M : Loc.Model F E) (hl : IsNonarchimedeanLocalField F)
    (e : E ≃ₐ[F] F × F) (he : ∀ x, e (M.L.cj x) = (e x).swap)
    (V : Type) [AddCommGroup V] [Module E V] (H : Loc.HermSp M V) (Λ : Submodule M.L.O V)
    (hΛ : H.IsSelfDual Λ) {n : ℕ} (β : Module.Basis (Fin n) E V) :
    ∃ (π : V ≃+ (Fin n → F) × (Fin n → F)) (Ph : Matrix (Fin n) (Fin n) 𝒪[F]), IsSplitCoord e H Λ π Ph := by
  classical
  have hO : ∀ x : E, x ∈ M.L.O ↔ (e x).1 ∈ 𝒪[F] ∧ (e x).2 ∈ 𝒪[F] := fun x => integral_split_count F E M.L hl e x
  set A := amat H e β with hA
  set ε₁ : E := e.symm (1, 0) with hε₁
  set ε₂ : E := e.symm (0, 1) with hε₂
  have he₁ : e ε₁ = (1, 0) := by simp [ε₁]
  have he₂ : e ε₂ = (0, 1) := by simp [ε₂]
  have hε₁O : ε₁ ∈ M.L.O := (hO _).2 (by rw [he₁]; exact ⟨one_mem _, zero_mem _⟩)
  have hε₂O : ε₂ ∈ M.L.O := (hO _).2 (by rw [he₂]; exact ⟨zero_mem _, one_mem _⟩)
  have h1 : ∀ x, tau e β ((sig e β x).1, 0) = ε₁ • x := by
    intro x
    have := tau_smul e β ε₁ (sig e β x)
    rw [he₁, tau_sig] at this
    simpa using this
  have h2 : ∀ x, tau e β (0, (sig e β x).2) = ε₂ • x := by
    intro x
    have := tau_smul e β ε₂ (sig e β x)
    rw [he₂, tau_sig] at this
    simpa using this
  have memΛ : ∀ x, x ∈ Λ ↔ tau e β ((sig e β x).1, 0) ∈ Λ ∧ tau e β (0, (sig e β x).2) ∈ Λ := by
    intro x
    constructor
    · intro hx
      rw [h1, h2]
      exact ⟨Λ.smul_mem (⟨ε₁, hε₁O⟩ : M.L.O) hx, Λ.smul_mem (⟨ε₂, hε₂O⟩ : M.L.O) hx⟩
    · rintro ⟨ha, hb⟩
      have : x = tau e β ((sig e β x).1, 0) + tau e β (0, (sig e β x).2) := by
        rw [← tau_add, Prod.mk_add_mk, add_zero, zero_add]
        exact (tau_sig e β x).symm
      rw [this]
      exact Λ.add_mem ha hb

  let S₁ : Submodule 𝒪[F] (Fin n → F) :=
    { carrier := {u | tau e β (u, 0) ∈ Λ}
      add_mem' := by
        intro u v hu hv
        simp only [Set.mem_ofPred_eq] at hu hv ⊢
        have : ((u + v, 0) : (Fin n → F) × (Fin n → F)) = (u, 0) + (v, 0) := by simp
        rw [this, tau_add]
        exact Λ.add_mem hu hv
      zero_mem' := by
        simp only [Set.mem_ofPred_eq]
        have : ((0, 0) : (Fin n → F) × (Fin n → F)) = 0 := rfl
        rw [this, tau_zero]
        exact Λ.zero_mem
      smul_mem' := by
        intro c u hu
        simp only [Set.mem_ofPred_eq] at hu ⊢
        set a : E := algebraMap F E (c : F) with ha
        have hea : e a = ((c : F), (c : F)) := by simp [a]
        have haO : a ∈ M.L.O := (hO a).2 (by rw [hea]; exact ⟨c.2, c.2⟩)
        have := tau_smul e β a (u, 0)
        rw [hea] at this
        have hcu : ((c • u, 0) : (Fin n → F) × (Fin n → F)) = ((c : F) • u, (c : F) • (0 : Fin n → F)) := by
          rw [smul_zero]
          rfl
        rw [hcu, this]
        exact Λ.smul_mem (⟨a, haO⟩ : M.L.O) hu }
  have hS₁ : ∀ u, u ∈ S₁ ↔ tau e β (u, 0) ∈ Λ := fun u => Iff.rfl
  have hsigS : ∀ y ∈ Λ, (sig e β y).1 ∈ S₁ := by
    intro y hy
    rw [hS₁, h1]
    exact Λ.smul_mem (⟨ε₁, hε₁O⟩ : M.L.O) hy
  have hfg : S₁.FG := by
    obtain ⟨s, hs⟩ := hΛ.1
    refine ⟨s.image (fun g => (sig e β g).1), le_antisymm ?_ ?_⟩
    · rw [Submodule.span_le, Finset.coe_image]
      rintro _ ⟨g, hg, rfl⟩
      exact hsigS g (hs ▸ Submodule.subset_span hg)
    · intro u hu
      rw [Finset.coe_image]
      have hu' : tau e β (u, 0) ∈ Submodule.span M.L.O (s : Set V) := by rw [hs]; exact hu
      have key : ∀ y ∈ Submodule.span M.L.O (s : Set V),
          (sig e β y).1 ∈ Submodule.span 𝒪[F] ((fun g => (sig e β g).1) '' (s : Set V)) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem g hg => exact Submodule.subset_span ⟨g, hg, rfl⟩
        | zero => rw [sig_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [sig_add]; exact Submodule.add_mem _ hx hy
        | smul a x _ hx =>
          have hs' : (sig e β (a • x)).1 = (e (a : E)).1 • (sig e β x).1 := by
            rw [show a • x = (a : E) • x from rfl, sig_smul]
          rw [hs']
          exact Submodule.smul_mem _ (⟨(e (a : E)).1, ((hO a).1 a.2).1⟩ : 𝒪[F]) hx
      have := key _ hu'
      rwa [sig_tau] at this
  have hsp : Submodule.span F (S₁ : Set (Fin n → F)) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have key : ∀ y ∈ Submodule.span E (Λ : Set V),
        (sig e β y).1 ∈ Submodule.span F (S₁ : Set (Fin n → F)) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem g hg => exact Submodule.subset_span (hsigS g hg)
      | zero => rw [sig_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [sig_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx =>
        rw [sig_smul]
        exact Submodule.smul_mem _ _ hx
    have := key (tau e β (u, 0)) (by rw [hΛ.2.1]; trivial)
    rwa [sig_tau] at this
  obtain ⟨bF, hbS, hbmem⟩ := latBasis_exists F n S₁ hfg hsp
  set Qm := qmat bF A with hQm

  have hpair : ∀ (x : V) (w : Fin n → F), e (H.h x (tau e β (0, w))) =
      (bF.equivFun (sig e β x).1 ⬝ᵥ (Qm *ᵥ w), 0) := by
    intro x w
    ext
    · rw [form_fst H e he, sig_tau, pair_basis bF]
    · rw [form_snd H e he, sig_tau]
      simp
  have hpair' : ∀ (y : V) (w : Fin n → F), e (H.h (tau e β (0, w)) y) =
      (0, bF.equivFun (sig e β y).1 ⬝ᵥ (Qm *ᵥ w)) := by
    intro y w
    rw [H.h_herm y (tau e β (0, w)), he, hpair]
    rfl
  have hinj : Function.Injective (Matrix.mulVecLin Qm) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    rw [Matrix.mulVecLin_apply] at hw
    have hz : ∀ x, H.h x (tau e β (0, w)) = 0 := by
      intro x
      apply e.injective
      rw [hpair, hw, dotProduct_zero, map_zero]
      rfl
    have hy : tau e β (0, w) = 0 := by
      apply H.nondeg
      intro z
      rw [H.h_herm z, hz, map_zero]
    have := congrArg (fun v => (sig e β v).2) hy
    simpa [sig_tau, sig_zero] using this
  let Qe : (Fin n → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.ofInjectiveEndo (Matrix.mulVecLin Qm) hinj
  let σ : V ≃+ (Fin n → F) × (Fin n → F) :=
    { toFun := sig e β
      invFun := tau e β
      left_inv := tau_sig e β
      right_inv := sig_tau e β
      map_add' := sig_add e β }
  let π : V ≃+ (Fin n → F) × (Fin n → F) :=
    σ.trans (AddEquiv.prodCongr bF.equivFun.toAddEquiv Qe.toAddEquiv)
  have hπ : ∀ x, π x = (bF.equivFun (sig e β x).1, Qm *ᵥ (sig e β x).2) := fun x => rfl

  have hdual : ∀ w, tau e β (0, w) ∈ Λ ↔ ∀ k, (Qm *ᵥ w) k ∈ 𝒪[F] := by
    intro w
    rw [hΛ.2.2]
    constructor
    · intro hall k
      have hy : tau e β (bF k, 0) ∈ Λ := hbS k
      have := ((hO _).1 (hall _ hy)).2
      rw [hpair', sig_tau] at this
      have hsingle : bF.equivFun (bF k) = Pi.single k 1 := by
        ext j
        rw [Module.Basis.equivFun_self]
        simp [Pi.single_apply, eq_comm]
      simpa [hsingle, single_dotProduct] using this
    · intro hq y hy
      rw [hO, hpair']
      refine ⟨zero_mem _, ?_⟩
      have hc := (hbmem _).1 (hsigS y hy)
      simp only [dotProduct, Module.Basis.equivFun_apply]
      exact Subring.sum_mem _ fun k _ => Subring.mul_mem _ (hc k) (hq k)
  refine ⟨π, 1, ?_, ?_, by simp, ?_⟩
  · intro a x
    rw [hπ, hπ, sig_smul]
    simp only [map_smul, Matrix.mulVec_smul]
  · intro x
    rw [memΛ, ← hS₁, hbmem, hdual, hπ]
    simp only [Module.Basis.equivFun_apply]
  · intro x y
    rw [hπ, hπ, one_sum, one_sum]
    ext
    · rw [form_fst H e he, pair_basis bF]
    · rw [form_snd H e he, pair_basis bF]
end PI.UnitaryGroupMassFormula.CntFormula
