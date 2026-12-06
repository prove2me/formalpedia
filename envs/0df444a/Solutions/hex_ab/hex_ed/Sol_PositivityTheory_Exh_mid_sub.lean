-- Prove2me | solution 1 for PositivityTheory.Exh.mid_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:43:53.435503+00:00
-- url     : https://prove2.me/submissions/9f8d0641-e74d-4b03-b3a5-8a3784e19d9a

import Mathlib
import Definitions.hex_a2.hex_b2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_MidExact
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_8e.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthExistsCoatomStatement
import Definitions.hex_2e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContraMapInjective
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_b6.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskySegmentClassExistsForEveryPlacing
import Definitions.hex_70.hex_12.Def_CompanionTheory_AutomorphicTheory_HeckeStandardModules_EqZeroOfCompAt
import Definitions.hex_80.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_MidGen
import Theorems.hex_45.hex_66.Thm_PositivityTheory_Exh_codSub_injective
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_e8.hex_2b.Thm_GlobalTheory_ParIndExact_isSubquotient_subQuot
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_0a.hex_d8.Thm_GlobalTheory_SegmentClass_subIncl_injective
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_SmGL_IrrRep_nonempty_equiv_rep
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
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
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
open GlobalTheory.LocGL.ProjLine (quot quotMk)
open GlobalTheory.SegmentClass (rangeEquiv subIncl subIncl_injective)
open PositivityTheory PositivityTheory.Exh
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {m N : ℕ}
  (T : ∀ {V : Type} [AddCommGroup V] [Module ℂ V], Representation ℂ (GL (Fin m) k) V → GlobalTheory.ProdFlatten.BR k N)
  (Tm : ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {τ : Representation ℂ (GL (Fin m) k) V}
    {τ' : Representation ℂ (GL (Fin m) k) W}, τ.IntertwiningMap τ' → (T τ).ρ.IntertwiningMap (T τ').ρ)
  (hT : ∀ {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    {τ₁ : Representation ℂ (GL (Fin m) k) V} {τ₂ : Representation ℂ (GL (Fin m) k) W} {τ₃ : Representation ℂ (GL (Fin m) k) U}
    (f : τ₁.IntertwiningMap τ₂) (g : τ₂.IntertwiningMap τ₃), Function.Injective f → Function.Exact f g →
      Function.Injective (Tm f) ∧ Function.Exact (Tm f) (Tm g))
include hT
namespace PositivityTheory.Exh
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {P : Representation ℂ (GL (Fin m) k) V}
    (hP : HasFiniteLength P) (hs : IsSmooth P) (x : IrrCl (GL (Fin N) k)) (S : Subrepresentation P)
    (hx : ∃ f : x.rep.ρ.IntertwiningMap (T S.toRepresentation).ρ, Function.Injective f) :
    ∃ c : IrrCl (GL (Fin m) k), IsSubquotient c.rep.ρ P ∧
      ∃ f : x.rep.ρ.IntertwiningMap (T c.rep.ρ).ρ, Function.Injective f := by
  have hInj : ∀ {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
      {σ₁ : Representation ℂ (GL (Fin m) k) A} {σ₂ : Representation ℂ (GL (Fin m) k) B}
      (f : σ₁.IntertwiningMap σ₂), Function.Injective f → Function.Injective (Tm f) := by
    intro A B _ _ _ _ σ₁ σ₂ f hf
    refine (hT f (quotMk (Representation.IntertwiningMap.range σ₁ σ₂ f)) hf ?_).1
    intro y
    show (Representation.IntertwiningMap.range σ₁ σ₂ f).toSubmodule.mkQ y = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Representation.IntertwiningMap.mem_range σ₁ σ₂ f y
  have hzero : ∀ {A : Type} [AddCommGroup A] [Module ℂ A] {σ : Representation ℂ (GL (Fin m) k) A},
      Subsingleton A → Subsingleton (T σ).V := by
    intro A _ _ σ hA
    have h0inj : Function.Injective (0 : σ.IntertwiningMap σ) := fun a b _ => Subsingleton.elim a b
    have h0ex : Function.Exact (0 : σ.IntertwiningMap σ) (0 : σ.IntertwiningMap σ) := by
      intro y
      exact ⟨fun _ => ⟨y, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
    obtain ⟨hI, hE⟩ := hT (0 : σ.IntertwiningMap σ) (0 : σ.IntertwiningMap σ) h0inj h0ex
    have hz : ∀ z, Tm (0 : σ.IntertwiningMap σ) z = 0 := by
      intro z
      have h1 : Tm (0 : σ.IntertwiningMap σ) (Tm (0 : σ.IntertwiningMap σ) z) = 0 := (hE _).2 ⟨z, rfl⟩
      apply hI
      rw [h1, map_zero]
    refine ⟨fun a b => hI ?_⟩
    rw [hz a, hz b]
  have hwf := (hasFiniteLength_iff_wellFounded P).1 hP
  obtain ⟨S₀, hS₀, hmin⟩ := (@wellFounded_lt _ _ hwf.2).has_min
    {W : Subrepresentation P | ∃ f : x.rep.ρ.IntertwiningMap (T W.toRepresentation).ρ, Function.Injective f}
    ⟨S, hx⟩
  have hmin' : ∀ W : Subrepresentation P,
      (∃ f : x.rep.ρ.IntertwiningMap (T W.toRepresentation).ρ, Function.Injective f) → ¬ W < S₀ :=
    fun W hW => hmin W hW
  have hS₀' : ∃ f : x.rep.ρ.IntertwiningMap (T S₀.toRepresentation).ρ, Function.Injective f := hS₀
  obtain ⟨f₀, hf₀⟩ := hS₀'
  have hne : S₀ ≠ ⊥ := by
    intro h0
    subst h0
    haveI : Subsingleton (↥(⊥ : Subrepresentation P).toSubmodule) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have ha : (a : V) = 0 := (Submodule.mem_bot ℂ).1 a.2
      have hb : (b : V) = 0 := (Submodule.mem_bot ℂ).1 b.2
      rw [ha, hb]
    haveI := hzero (σ := (⊥ : Subrepresentation P).toRepresentation) inferInstance
    haveI : Subsingleton x.rep.V := ⟨fun a b => hf₀ (Subsingleton.elim _ _)⟩
    haveI := x.rep.irr
    refine not_subsingleton (Subrepresentation x.rep.ρ) ⟨fun a b => Subrepresentation.ext (Submodule.ext fun v => ?_)⟩
    rw [Subsingleton.elim v 0]
    exact iff_of_true a.toSubmodule.zero_mem b.toSubmodule.zero_mem
  have hbot : ⊥ < S₀ := bot_lt_iff_ne_bot.2 hne
  obtain ⟨U, hU, hmax⟩ := (@wellFounded_gt _ _ hwf.1).has_min {W : Subrepresentation P | W < S₀} ⟨⊥, hbot⟩
  have hU' : U < S₀ := hU
  have hcov : U ⋖ S₀ := ⟨hU', fun W hUW hWS => hmax W hWS hUW⟩
  have hle : U.toSubmodule ≤ S₀.toSubmodule := hU'.le
  let ι : U.toRepresentation.IntertwiningMap S₀.toRepresentation :=
    ⟨Submodule.inclusion hle, fun g => LinearMap.ext fun v => Subtype.ext rfl⟩
  let p : S₀.toRepresentation.IntertwiningMap (subQuot S₀ U) :=
    ⟨(Submodule.comap S₀.toSubmodule.subtype U.toSubmodule).mkQ, fun g => LinearMap.ext fun v => rfl⟩
  have hιinj : Function.Injective ι := by
    intro a b h
    have h2 := congrArg (fun z : S₀.toSubmodule => (z : V)) h
    exact Subtype.ext h2
  have hex : Function.Exact ι p := by
    intro y
    show Submodule.Quotient.mk y = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    constructor
    · intro h
      exact ⟨⟨y, h⟩, rfl⟩
    · rintro ⟨u, rfl⟩
      exact u.2
  obtain ⟨hTι, hTex⟩ := hT ι p hιinj hex
  let g := (Tm p).comp f₀
  rcases x.rep.irr.eq_bot_or_eq_top (Representation.IntertwiningMap.ker _ _ g) with hk | hk
  · have hginj : Function.Injective g := by
      intro a b hab
      have hmem : a - b ∈ Representation.IntertwiningMap.ker _ _ g := by
        rw [Representation.IntertwiningMap.mem_ker, map_sub, hab, sub_self]
      rw [hk] at hmem
      exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 hmem)
    have hirr : (subQuot S₀ U).IsIrreducible := isIrreducible_subQuot hcov
    have hsm : IsSmooth (subQuot S₀ U) := (GlobalTheory.ParIndExact.isSubquotient_subQuot S₀ U).isSmooth hs
    let σ : IrrRep (GL (Fin m) k) := ⟨_, subQuot S₀ U, hsm, hirr⟩
    obtain ⟨e⟩ := IrrRep.nonempty_equiv_rep σ
    refine ⟨σ.cl, ?_, (Tm e.symm.toIntertwiningMap).comp g, ?_⟩
    · exact (IsSubquotient.of_injective e.toIntertwiningMap e.left_inv.injective).trans
        (GlobalTheory.ParIndExact.isSubquotient_subQuot S₀ U)
    · exact fun a b hab => hginj (hInj e.symm.toIntertwiningMap e.symm.left_inv.injective hab)
  · exfalso
    have hall : ∀ v, f₀ v ∈ (Representation.IntertwiningMap.range _ _ (Tm ι)).toSubmodule := by
      intro v
      have hv : v ∈ Representation.IntertwiningMap.ker _ _ g := by
        rw [hk]
        exact Submodule.mem_top
      rw [Representation.IntertwiningMap.mem_ker, Representation.IntertwiningMap.comp_apply] at hv
      exact (Representation.IntertwiningMap.mem_range _ _ _ _).2 ((hTex (f₀ v)).1 hv)
    have h1inj : Function.Injective (codSub f₀ _ hall) := codSub_injective f₀ _ hall hf₀
    let e := rangeEquiv (Tm ι) hTι
    exact hmin' U ⟨e.symm.toIntertwiningMap.comp (codSub f₀ _ hall),
      fun a b hab => h1inj (e.symm.left_inv.injective hab)⟩ hU'
end PositivityTheory.Exh
