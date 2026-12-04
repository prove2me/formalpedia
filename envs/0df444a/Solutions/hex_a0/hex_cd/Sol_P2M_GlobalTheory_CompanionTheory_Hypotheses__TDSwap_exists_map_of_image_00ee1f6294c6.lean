-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__TDSwap_exists_map_of_image_00ee1f6294c6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:21:10.605842+00:00
-- url     : https://prove2.me/submissions/055fe9a3-018b-4f2d-b391-b8f9da2508c4

import Mathlib
import Definitions.hex_bc.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__TotallyDisjointProductIrreducible_1cc3625b64e61d10
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupercuspidalSupportUniqueGL
import Definitions.hex_ff.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCuspidalSupportIrreducibleSmoothGL
import Definitions.hex_58.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GeometricLemmaCellOneBlockSwapEquiv
import Definitions.hex_a9.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalJacquetSubquotientAtMostOneNonemptyBlock
import Definitions.hex_e2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspidalPairIrreducibleProduct
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_e5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PiExteriorTensorSmoothIrreducibleIsIrreducible
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_5a.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_EqOfSubsingletonStep
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e8.hex_2c.Thm_GlobalTheory_CuspRep_ParLaws_isSubquotient_comp
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_da.hex_6a.Thm_GlobalTheory_LocGL_SupportUnique_isSubquotient_comp
import Theorems.hex_58.hex_24.Thm_GlobalTheory_LocGL_SupportUnique_isSubquotient_of_span
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL.SupportUnique
variable {G H V Y Y' W₀ W₁ : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Y'] [Module ℂ Y'] [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
namespace GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap
theorem _root_.solution (ψ : H →* G) {A : Representation ℂ H W₀} {B : Representation ℂ H W₁}
    (hB : B.IsIrreducible) (hAB : ¬ IsSubquotient B A) {μ : Representation ℂ G V} {τ : Representation ℂ G Y}
    {ρ : Representation ℂ G Y'} (hτ : τ.IsIrreducible) (hρ : ρ.IsIrreducible)
    (X : Subrepresentation μ) (a : X.toRepresentation.Equiv τ) (q : μ.IntertwiningMap ρ)
    (hqs : Function.Surjective q) (hq : ∀ v, q v = 0 ↔ v ∈ X.toSubmodule)
    (hBτ : IsSubquotient B (τ.comp ψ : Representation ℂ H Y))
    (ι₀ : A.IntertwiningMap (μ.comp ψ)) (hι₀ : ι₀ ≠ 0)
    (hdec : ∀ g, ∃ (h : H) (g' : G), g = ψ h * g' ∧ ∀ x, ψ x * g' = g' * ψ x) :
    ∃ (φ : μ.IntertwiningMap τ) (v : V), φ v ≠ 0 := by
  classical
  haveI := hτ
  haveI := hρ
  let W' := imageSub ψ A μ hdec
  have hWspan : W'.toSubmodule =
      Submodule.span ℂ {u | ∃ (ι : A.IntertwiningMap (μ.comp ψ)) (w : W₀), ι w = u} := rfl
  have hmemW : ∀ (ι : A.IntertwiningMap (μ.comp ψ)) (w : W₀), ι w ∈ W'.toSubmodule :=
    fun ι w => Submodule.subset_span ⟨ι, w, rfl⟩
  let P' : Subrepresentation τ :=
    { toSubmodule := W'.toSubmodule.comap (X.toSubmodule.subtype ∘ₗ a.symm.toIntertwiningMap.toLinearMap)
      apply_mem_toSubmodule := by
        intro g y hy
        rw [Submodule.mem_comap] at hy ⊢
        show ((a.symm.toIntertwiningMap (τ g y) : X.toSubmodule) : V) ∈ W'.toSubmodule
        rw [Representation.IntertwiningMap.isIntertwining _ _ a.symm.toIntertwiningMap g y]
        exact W'.apply_mem_toSubmodule g hy }
  rcases eq_bot_or_eq_top P' with hP | hP
  · have hXW0 : ∀ x : V, x ∈ X.toSubmodule → x ∈ W'.toSubmodule → x = 0 := by
      intro x hx hxW
      have h1 : a ⟨x, hx⟩ ∈ P'.toSubmodule := by
        rw [Submodule.mem_comap]
        show ((a.symm (a ⟨x, hx⟩) : X.toSubmodule) : V) ∈ W'.toSubmodule
        rw [a.symm_apply_apply]
        exact hxW
      rw [hP] at h1
      have h2 : a ⟨x, hx⟩ = 0 := (Submodule.mem_bot ℂ).1 h1
      have h3 : (⟨x, hx⟩ : X.toSubmodule) = 0 := by
        rw [← a.symm_apply_apply ⟨x, hx⟩, h2]
        exact map_zero a.symm.toIntertwiningMap
      exact congrArg Subtype.val h3
    have hqW : ∀ w1 w2 : V, w1 ∈ W'.toSubmodule → w2 ∈ W'.toSubmodule → q w1 = q w2 → w1 = w2 := by
      intro w1 w2 h1 h2 h12
      have h3 : w1 - w2 ∈ X.toSubmodule := by rw [← hq, map_sub, h12, sub_self]
      exact sub_eq_zero.1 (hXW0 _ h3 (W'.toSubmodule.sub_mem h1 h2))
    let incl : W'.toRepresentation.IntertwiningMap μ :=
      ⟨W'.toSubmodule.subtype, fun g => LinearMap.ext fun _ => rfl⟩
    let r := q.comp incl
    have hι : ∃ w, ι₀ w ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hι₀ (Representation.IntertwiningMap.ext (LinearMap.ext hcon))
    obtain ⟨w0, hw0⟩ := hι
    have hrange : r.range = ⊤ := by
      rcases eq_bot_or_eq_top r.range with h | h
      · exfalso
        have hm : r ⟨ι₀ w0, hmemW ι₀ w0⟩ ∈ r.range.toSubmodule := LinearMap.mem_range_self r.toLinearMap _
        rw [h] at hm
        have h0 : q (ι₀ w0) = 0 := (Submodule.mem_bot ℂ).1 hm
        exact hw0 (hXW0 _ ((hq _).1 h0) (hmemW ι₀ w0))
      · exact h
    have hrs : Function.Surjective r := by
      intro y
      have hy : y ∈ r.range.toSubmodule := by rw [hrange]; exact Submodule.mem_top
      obtain ⟨x, hx⟩ := LinearMap.mem_range.1 hy
      exact ⟨x, hx⟩
    have hri : Function.Injective r := by
      intro x1 x2 h12
      exact Subtype.ext (hqW _ _ x1.2 x2.2 h12)
    let e : W'.toSubmodule ≃ₗ[ℂ] Y' := LinearEquiv.ofBijective r.toLinearMap ⟨hri, hrs⟩
    let s : V →ₗ[ℂ] V := W'.toSubmodule.subtype ∘ₗ e.symm.toLinearMap ∘ₗ q.toLinearMap
    have hsW : ∀ v, s v ∈ W'.toSubmodule := fun v => (e.symm (q v)).2
    have hqs' : ∀ v, q (s v) = q v := by
      intro v
      show r (e.symm (q v)) = q v
      exact e.apply_symm_apply (q v)
    have hsg : ∀ (g : G) (v : V), s (μ g v) = μ g (s v) := by
      intro g v
      apply hqW _ _ (hsW _) (W'.apply_mem_toSubmodule g (hsW v))
      rw [hqs', Representation.IntertwiningMap.isIntertwining _ _ q,
        Representation.IntertwiningMap.isIntertwining _ _ q, hqs']
    have hPX : ∀ v, v - s v ∈ X.toSubmodule := by
      intro v
      rw [← hq, map_sub, hqs', sub_self]
    let P : V →ₗ[ℂ] X.toSubmodule :=
      LinearMap.codRestrict X.toSubmodule (LinearMap.id - s) (fun v => hPX v)
    let φL : V →ₗ[ℂ] Y := a.toIntertwiningMap.toLinearMap ∘ₗ P
    have hPg : ∀ (g : G) (v : V), P (μ g v) = X.toRepresentation g (P v) := by
      intro g v
      apply Subtype.ext
      show μ g v - s (μ g v) = μ g (v - s v)
      rw [hsg, map_sub]
    have hφ : ∀ (g : G) (v : V), φL (μ g v) = τ g (φL v) := by
      intro g v
      show a.toIntertwiningMap (P (μ g v)) = τ g (a.toIntertwiningMap (P v))
      rw [hPg]
      exact Representation.IntertwiningMap.isIntertwining _ _ a.toIntertwiningMap g (P v)
    have hY : ∃ y : Y, y ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply (bot_ne_top : (⊥ : Subrepresentation τ) ≠ ⊤)
      apply Subrepresentation.toSubmodule_injective
      ext y
      rw [hcon y]
      exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
    obtain ⟨y, hy⟩ := hY
    refine ⟨φL.intertwiningMap_of_isIntertwiningMap μ τ hφ, ((a.symm y : X.toSubmodule) : V), ?_⟩
    show a.toIntertwiningMap (P _) ≠ 0
    have hq0 : q ((a.symm y : X.toSubmodule) : V) = 0 := (hq _).2 (a.symm y).2
    have hs0 : s ((a.symm y : X.toSubmodule) : V) = 0 := by
      show ((e.symm (q _) : W'.toSubmodule) : V) = 0
      rw [hq0, map_zero]
      rfl
    have hP0 : P ((a.symm y : X.toSubmodule) : V) = a.symm y := by
      apply Subtype.ext
      show ((a.symm y : X.toSubmodule) : V) - s ((a.symm y : X.toSubmodule) : V) = ((a.symm y : X.toSubmodule) : V)
      rw [hs0, sub_zero]
    rw [hP0]
    change a (a.symm y) ≠ 0
    rw [a.apply_symm_apply]
    exact hy
  · exfalso
    apply hAB
    have hXW : ∀ x ∈ X.toSubmodule, x ∈ W'.toSubmodule := by
      intro x hx
      have h1 : a ⟨x, hx⟩ ∈ P'.toSubmodule := by rw [hP]; exact Submodule.mem_top
      rw [Submodule.mem_comap] at h1
      have h2 : ((a.symm (a ⟨x, hx⟩) : X.toSubmodule) : V) ∈ W'.toSubmodule := h1
      rw [a.symm_apply_apply] at h2
      exact h2
    let f : τ.IntertwiningMap W'.toRepresentation :=
      ⟨LinearMap.codRestrict W'.toSubmodule (X.toSubmodule.subtype ∘ₗ a.symm.toIntertwiningMap.toLinearMap)
        (fun y => hXW _ (a.symm y).2), fun g => by
          refine LinearMap.ext fun y => ?_
          apply Subtype.ext
          show ((a.symm.toIntertwiningMap (τ g y) : X.toSubmodule) : V) =
            μ g ((a.symm.toIntertwiningMap y : X.toSubmodule) : V)
          rw [Representation.IntertwiningMap.isIntertwining _ _ a.symm.toIntertwiningMap g y]
          rfl⟩
    have hfi : Function.Injective f := by
      intro y1 y2 h12
      have h4 : ((f y1 : W'.toSubmodule) : V) = ((f y2 : W'.toSubmodule) : V) := congrArg Subtype.val h12
      have h3 : a.symm y1 = a.symm y2 := Subtype.ext h4
      rw [← a.apply_symm_apply y1, ← a.apply_symm_apply y2, h3]
    have hsub1 : IsSubquotient τ W'.toRepresentation := GlobalTheory.SmGL.IsSubquotient.of_injective f hfi
    have hsub2 := GlobalTheory.LocGL.SupportUnique.isSubquotient_comp hsub1 ψ
    have hsub3 := GlobalTheory.SmGL.IsSubquotient.trans hBτ hsub2
    have hspan : Submodule.span ℂ {u : W'.toSubmodule |
        ∃ (ι : A.IntertwiningMap (W'.toRepresentation.comp ψ)) (w : W₀), ι w = u} = ⊤ := by
      apply Submodule.map_injective_of_injective W'.toSubmodule.injective_subtype
      rw [Submodule.map_span, Submodule.map_subtype_top]
      refine Eq.trans ?_ hWspan.symm
      congr 1
      ext u
      constructor
      · rintro ⟨u', ⟨ι, w, rfl⟩, rfl⟩
        refine ⟨⟨W'.toSubmodule.subtype ∘ₗ ι.toLinearMap, fun g => LinearMap.ext fun w' => ?_⟩, w, rfl⟩
        exact congrArg Subtype.val (Representation.IntertwiningMap.isIntertwining _ _ ι g w')
      · rintro ⟨ι, w, rfl⟩
        refine ⟨⟨ι w, hmemW ι w⟩, ⟨⟨LinearMap.codRestrict W'.toSubmodule ι.toLinearMap (fun w' => hmemW ι w'),
          fun g => LinearMap.ext fun w' => ?_⟩, w, rfl⟩, rfl⟩
        apply Subtype.ext
        exact Representation.IntertwiningMap.isIntertwining _ _ ι g w'
    exact GlobalTheory.LocGL.SupportUnique.isSubquotient_of_span hB hsub3 hspan
end GlobalTheory.CompanionTheory.Hypotheses₂.TDSwap
