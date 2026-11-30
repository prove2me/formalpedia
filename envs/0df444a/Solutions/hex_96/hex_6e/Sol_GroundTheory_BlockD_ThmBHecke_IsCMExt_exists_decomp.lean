-- Prove2me | solution 1 for GroundTheory.BlockD.ThmBHecke.IsCMExt.exists_decomp
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T04:50:24.240671+00:00
-- url     : https://prove2.me/submissions/0247857e-137e-4971-ac24-a47d68edd4dc

import Definitions.hex_42.hex_0b.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeIdem
import Definitions.hex_ab.hex_79.Def_GroundTheory_IdeleRoots_TorusPowers_HeckeTensor
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GroundTheory.BlockD GroundTheory.BlockD.ThmBHecke HeckeCharacterZeroLocus.ThmBIn NumberField IsDedekindDomain
open scoped TensorProduct NumberField.AdeleRing

theorem aux_single {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) :
    (finSingleOne w : FiniteAdeleRing (𝓞 K) K) * finSingleOne w = finSingleOne w := by
  classical
  refine RestrictedProduct.ext _ _ (fun u => ?_)
  show (Pi.single (M := fun u : HeightOneSpectrum (𝓞 K) ↦ u.adicCompletion K) w 1) u
      * (Pi.single (M := fun u : HeightOneSpectrum (𝓞 K) ↦ u.adicCompletion K) w 1) u
      = (Pi.single (M := fun u : HeightOneSpectrum (𝓞 K) ↦ u.adicCompletion K) w 1) u
  by_cases h : u = w
  · subst h; rw [Pi.single_eq_same, mul_one]
  · rw [Pi.single_eq_of_ne h, mul_zero]
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped TensorProduct NumberField.AdeleRing
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.ThmBIn GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  GroundTheory.Global.SemiLocal
open GroundTheory GroundTheory.BlockD
open GroundTheory.BlockD.ThmBHecke
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E}
theorem _root_.solution (h : IsCMExt F E σ) :
    ∃ θ : E, θ ≠ 0 ∧ σ θ = -θ ∧ ∀ x : E, ∃ s t : F, x = s • (1 : E) + t • θ  := by
  obtain ⟨_, hE, hdim, hconj⟩ := h
  have inv : ∀ x : E, σ (σ x) = x := by
    intro x
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    apply τ.injective
    rw [hconj, hconj, star_star]
  have ne : ∃ x : E, σ x ≠ x := by
    by_contra hc
    push Not at hc
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    have real : ComplexEmbedding.IsReal τ := by
      refine RingHom.ext (fun x => ?_)
      have := hconj τ x
      rw [hc] at this
      exact this.symm
    have : InfinitePlace.IsReal (InfinitePlace.mk τ) := InfinitePlace.isReal_mk_iff.2 real
    exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) this
  obtain ⟨y, hy⟩ := ne
  set θ := y - σ y with hθ
  have hθ0 : θ ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
  have hσθ : σ θ = -θ := by rw [hθ, map_sub, inv, neg_sub]
  refine ⟨θ, hθ0, hσθ, fun x => ?_⟩
  have li : LinearIndependent F ![(1 : E), θ] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have ms : ∀ (a : F) (z : E), σ (a • z) = a • σ z := fun a z => σ.toLinearMap.map_smul a z
    have h2 := congrArg σ h
    rw [map_add, ms, ms, map_one, hσθ, map_zero, smul_neg] at h2
    have hs : s • (1 : E) = 0 := by
      have : (2 : E) * (s • (1 : E)) = 0 := by linear_combination h + h2
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    have hs0 : s = 0 := (smul_eq_zero.1 hs).resolve_right one_ne_zero
    refine ⟨hs0, ?_⟩
    rw [hs0, zero_smul, zero_add] at h
    exact (smul_eq_zero.1 h).resolve_right hθ0
  have sp : Submodule.span F (Set.range ![(1 : E), θ]) = ⊤ :=
    li.span_eq_top_of_card_eq_finrank (by rw [hdim]; rfl)
  have hx : x ∈ Submodule.span F (Set.range ![(1 : E), θ]) := by rw [sp]; trivial
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union,
    Submodule.mem_span_pair] at hx
  obtain ⟨s, t, h⟩ := hx
  exact ⟨s, t, h.symm⟩

