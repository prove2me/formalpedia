-- Prove2me | solution 1 for GlobalTheory.NewPrime.LocalRing.exists_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:16:14.619003+00:00
-- url     : https://prove2.me/submissions/14af5728-6ca0-4149-acc8-1d5285fdc3ce

import Mathlib
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VecPairApply
import Definitions.hex_78.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteLocalRingPolyDividesVarPow
import Theorems.hex_9f.hex_92.Thm_GlobalTheory_NewPrime_LocalRing_adjoinRoot_eq_zero
import Theorems.hex_e7.hex_c3.Thm_GlobalTheory_NewPrime_LocalRing_exists_primitive
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Polynomial
namespace GlobalTheory.NewPrime.LocalRing
private theorem finite_adjoinRoot_of_monic {R : Type} [CommRing R] [Finite R] {g : R[X]}
    (hg : g.Monic) : Finite (AdjoinRoot g) := by
  haveI := (AdjoinRoot.powerBasis' hg).finite
  exact Module.finite_of_finite R
end GlobalTheory.NewPrime.LocalRing
end

set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NewPrime GlobalTheory.NewPrime.LocalRing
namespace GlobalTheory.NewPrime.LocalRing
theorem _root_.solution {R k L ι : Type} [CommRing R] [Finite R] [Field k] [Finite k] [Field L]
    [Algebra k L] [Algebra.IsAlgebraic k L] [Finite ι] (φ : R →+* k) (hφ : Function.Surjective φ)
    (π : R) (hπ : ∀ x, φ x = 0 → π ∣ x) (b : ι → L) :
    ∃ (S : Type) (_ : CommRing S) (_ : Finite S) (f : R →+* S) (ψ : S →+* L),
      Function.Injective f ∧ (∀ x, ψ (f x) = algebraMap k L (φ x)) ∧
      (∀ x, ψ x = 0 → f π ∣ x) ∧ ∀ q, ∃ s, ψ s = b q := by
  classical
  obtain ⟨α, hα⟩ := exists_primitive (k := k) b
  choose p hp using hα
  have hint : IsIntegral k α := (Algebra.IsAlgebraic.isAlgebraic α).isIntegral
  obtain ⟨g, hgmap, hgdeg, hgmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts _).2 (Polynomial.map_surjective φ hφ (minpoly k α))) (minpoly.monic hint)
  have hdegpos : 0 < g.natDegree := by
    rw [hgdeg]
    exact minpoly.natDegree_pos hint
  have hg0 : g.eval₂ ((algebraMap k L).comp φ) α = 0 := by
    rw [← Polynomial.eval₂_map, hgmap, ← Polynomial.aeval_def]
    exact minpoly.aeval k α
  refine ⟨AdjoinRoot g, inferInstance, finite_adjoinRoot_of_monic hgmon, AdjoinRoot.of g,
    AdjoinRoot.lift ((algebraMap k L).comp φ) α hg0, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    have h0 : AdjoinRoot.of g (x - y) * AdjoinRoot.root g ^ 0 = 0 := by
      rw [map_sub, hxy, sub_self, zero_mul]
    exact sub_eq_zero.1 (adjoinRoot_eq_zero hgmon hdegpos h0)
  · intro x
    rw [AdjoinRoot.lift_of]
    rfl
  · intro s hs
    obtain ⟨h, rfl⟩ := AdjoinRoot.mk_surjective s
    rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, ← Polynomial.aeval_def] at hs
    obtain ⟨t, ht⟩ := minpoly.dvd k α hs
    obtain ⟨t', rfl⟩ := Polynomial.map_surjective φ hφ t
    have he : ∀ n, (h - g * t').coeff n ∈ Ideal.span {π} := by
      intro n
      refine Ideal.mem_span_singleton.2 (hπ _ ?_)
      rw [← Polynomial.coeff_map, Polynomial.map_sub, Polynomial.map_mul, hgmap, ht, sub_self,
        Polynomial.coeff_zero]
    have he' : h - g * t' ∈ Ideal.span {C π} := by
      have h3 := (Ideal.mem_map_C_iff (I := Ideal.span {π})).2 he
      rwa [Ideal.map_span, Set.image_singleton] at h3
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.1 he'
    refine ⟨AdjoinRoot.mk g u, ?_⟩
    have hsplit : h = C π * u + g * t' := by
      rw [← hu]
      ring
    rw [hsplit, map_add, map_mul, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero, AdjoinRoot.mk_C]
  · intro q
    obtain ⟨r, hr⟩ := Polynomial.map_surjective φ hφ (p q)
    refine ⟨AdjoinRoot.mk g r, ?_⟩
    rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map, hr, ← Polynomial.aeval_def, hp q]
end GlobalTheory.NewPrime.LocalRing
