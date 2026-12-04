-- Prove2me | solution 1 for CompanionTheory.Exh.mid_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:41:53.213493+00:00
-- url     : https://prove2.me/submissions/aa127ee5-5062-4d0c-8a9c-2f31f27f4257

import Mathlib
import Definitions.hex_94.hex_e4.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_MidExact
import Definitions.hex_55.hex_cd.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_ZelevinskyCosets_Imports
import Definitions.hex_b5.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContragredientProductIrreducibleImports
import Definitions.hex_fe.hex_a8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_ParabolicInductionFiniteLength
import Definitions.hex_33.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLengthStatement
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicInductionInStagesProductOfProducts
import Definitions.hex_8e.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLengthExistsCoatomStatement
import Definitions.hex_2e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContraMapInjective
import Definitions.hex_16.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductHasFiniteLengthGL
import Definitions.hex_b6.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ZelevinskySegmentClassExistsForEveryPlacing
import Definitions.hex_d7.hex_7b.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_CuspidalExhaustion_MidGen
import Theorems.hex_23.hex_67.Thm_CompanionTheory_Exh_Tm_equiv_injective
import Theorems.hex_61.hex_9d.Thm_CompanionTheory_Exh_codSub_injective
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_0b.hex_49.Thm_GlobalTheory_BI_nontrivial_of_isIrreducible
import Theorems.hex_a0.hex_1d.Thm_GlobalTheory_CosocleOfContra_isIrreducible_quot
import Theorems.hex_cd.hex_3e.Thm_GlobalTheory_CosocleOfContra_isSmooth_quot
import Theorems.hex_d5.hex_4c.Thm_GlobalTheory_GLp_Supp_InInd_irr
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_12.hex_3d.Thm_GlobalTheory_JacFactor_nontrivial_of_isIrreducible
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_20.hex_87.Thm_GlobalTheory_ProdLength_hasFiniteLength_of_injective
import Theorems.hex_b7.hex_75.Thm_GlobalTheory_ProdReorder_Commutes_symm
import Theorems.hex_0a.hex_d8.Thm_GlobalTheory_SegmentClass_subIncl_injective
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_85.hex_54.Thm_GlobalTheory_SmGL_IsSubquotient_of_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a7.hex_1b.Thm_GlobalTheory_T_finite_length_exists_coatom
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_4a.hex_15.Thm_GroundTheory_Automorphic_IsSubquotient_of_surjective
import Theorems.hex_9a.hex_9d.Thm_GroundTheory_Automorphic_IsSubquotient_trans
import Theorems.hex_29.hex_8a.Thm_GroundTheory_Automorphic_Parabolic_Refines_trans
import Theorems.hex_7a.hex_49.Thm_GroundTheory_Automorphic_hasFiniteLength_of_injective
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
open CompanionTheory CompanionTheory.Exh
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
namespace CompanionTheory.Exh
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {P : Representation ℂ (GL (Fin m) k) V}
    (hP : HasFiniteLength P) (hs : IsSmooth P) (x : IrrCl (GL (Fin N) k)) (S : Subrepresentation P)
    (hx : ∃ f : x.rep.ρ.IntertwiningMap (T S.toRepresentation).ρ, Function.Injective f) :
    ∃ c : IrrCl (GL (Fin m) k), IsSubquotient c.rep.ρ P ∧
      ∃ f : x.rep.ρ.IntertwiningMap (T c.rep.ρ).ρ, Function.Injective f := by
  obtain ⟨-, hwf⟩ := (GlobalTheory.SmGL.hasFiniteLength_iff_wellFounded P).1 hP
  induction S using WellFoundedLT.induction with
  | _ S ih =>
  obtain ⟨f, hf⟩ := hx
  have hSsub : IsSubquotient S.toRepresentation P := IsSubquotient.of_injective (subIncl S) (subIncl_injective S)
  have hSs : IsSmooth S.toRepresentation := hSsub.isSmooth hs
  have hSf : HasFiniteLength S.toRepresentation :=
    GlobalTheory.ProdLength.hasFiniteLength_of_injective (subIncl S) (subIncl_injective S) hP
  haveI := x.rep.irr
  haveI : Nontrivial x.rep.V := GlobalTheory.SmGL.Model.nontrivial_of_isIrreducible x.rep.irr
  by_cases hnt : Nontrivial S.toSubmodule
  swap
  · exfalso
    rw [not_nontrivial_iff_subsingleton] at hnt
    let I := Representation.IntertwiningMap.id S.toRepresentation
    have hI : Function.Exact I I := fun y => ⟨fun _ => ⟨y, rfl⟩, fun _ => Subsingleton.elim _ _⟩
    obtain ⟨hinj, hex⟩ := hT I I (fun a b h => h) hI
    set F := Tm I
    have h0 : ∀ w : (T S.toRepresentation).V, w = 0 := fun w =>
      hinj (hinj (((hex (F w)).2 ⟨w, rfl⟩).trans ((congrArg F (map_zero F)).trans (map_zero F)).symm))
    obtain ⟨v, hv⟩ := exists_ne (0 : x.rep.V)
    exact hv (hf ((h0 (f v)).trans (h0 (f 0)).symm))
  obtain ⟨C, hC⟩ := GlobalTheory.T.finite_length_exists_coatom S.toRepresentation hSf hnt
  let q := Tm (quotMk C)
  by_cases h0 : ∀ v, q (f v) = 0
  ·
    have hexC : Function.Exact (subIncl C) (quotMk C) := fun y => by
      show C.toSubmodule.mkQ y = 0 ↔ _
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨fun h => ⟨⟨y, h⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.2⟩
    obtain ⟨hιinj, hexT⟩ := hT (subIncl C) (quotMk C) (subIncl_injective C) hexC
    set ι := Tm (subIncl C)
    have hmem : ∀ v, f v ∈ ι.range.toSubmodule := fun v => by
      obtain ⟨u, hu⟩ := (hexT (f v)).1 (h0 v)
      exact ⟨u, hu⟩
    let f1 := (rangeEquiv ι hιinj).symm.toIntertwiningMap.comp (codSub f ι.range hmem)
    have hf1 : Function.Injective f1 :=
      (rangeEquiv ι hιinj).symm.toLinearEquiv.injective.comp (codSub_injective f ι.range hmem hf)
    let j := (subIncl S).comp (subIncl C)
    have hj : Function.Injective j := (subIncl_injective S).comp (subIncl_injective C)
    let e' := rangeEquiv j hj
    have hlt : j.range < S := by
      refine lt_of_le_of_ne (fun v hv => ?_) fun e => hC.1 (eq_top_iff.2 fun y _ => ?_)
      · obtain ⟨c, rfl⟩ := hv
        exact (c : S.toSubmodule).2
      · have hy : (y : V) ∈ j.range := e.ge y.2
        obtain ⟨c, hc⟩ := hy
        have hcy : (c : S.toSubmodule) = y := Subtype.ext hc
        rw [← hcy]
        exact c.2
    exact ih _ hlt ⟨(Tm e'.toIntertwiningMap).comp f1,
      (Tm_equiv_injective T Tm hT e').comp hf1⟩
  ·
    let F := q.comp f
    have hker : F.ker = ⊥ := (eq_bot_or_eq_top F.ker).resolve_right fun e => h0 fun v => by
      have hv : v ∈ F.ker := e ▸ trivial
      exact hv
    have hFinj : Function.Injective F := fun a b hab => by
      have hm : a - b ∈ F.ker := by
        show F (a - b) = 0
        rw [map_sub, hab, sub_self]
      rw [hker] at hm
      exact sub_eq_zero.1 ((Submodule.mem_bot ℂ).1 hm)
    have hsq := GlobalTheory.CosocleOfContra.isSmooth_quot hSs C
    have hirr := GlobalTheory.CosocleOfContra.isIrreducible_quot hC
    let e := IrrGL.equivOf (quot C) hsq hirr
    refine ⟨(IrrGL.of (quot C) hsq hirr).2, ?_, (Tm e.toIntertwiningMap).comp F,
      (Tm_equiv_injective T Tm hT e).comp hFinj⟩
    exact (IsSubquotient.of_surjective e.toIntertwiningMap e.toLinearEquiv.surjective).trans
      ((IsSubquotient.of_surjective (quotMk C) C.toSubmodule.mkQ_surjective).trans hSsub)
end CompanionTheory.Exh
