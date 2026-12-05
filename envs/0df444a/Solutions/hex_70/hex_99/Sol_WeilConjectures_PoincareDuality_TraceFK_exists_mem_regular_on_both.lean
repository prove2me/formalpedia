-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.exists_mem_regular_on_both
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:59.881258+00:00
-- url     : https://prove2.me/submissions/1a2c02a1-b2cf-4139-891b-590f264a7a50

import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Regular.IsSMulRegular

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.exists_mem_regular_on_both`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

namespace WeilConjectures.PoincareDuality.TraceFK

open Set

/-- An ideal containing a regular element for each of two modules contains one regular for both -/
theorem _root_.solution {R M N : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (I : Ideal R) (hM : ∃ x ∈ I, IsSMulRegular M x) (hN : ∃ y ∈ I, IsSMulRegular N y) :
    ∃ z ∈ I, IsSMulRegular M z ∧ IsSMulRegular N z := by
  classical
  let S := associatedPrimes R M ∪ associatedPrimes R N
  have hS : S.Finite := (associatedPrimes.finite R M).union (associatedPrimes.finite R N)
  have hp : ∀ P ∈ S, P.IsPrime := by
    rintro P (h | h)
    · exact h.isPrime
    · exact h.isPrime
  have havoid (P : Ideal R) (hP : P ∈ S) : ¬ I ≤ P := by
    intro hIP
    rcases hP with hP | hP
    · obtain ⟨x, hx, hr⟩ := hM
      have hz : x ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) :=
        mem_iUnion₂.mpr ⟨P, hP, hIP hx⟩
      rw [biUnion_associatedPrimes_eq_compl_regular] at hz
      exact hz hr
    · obtain ⟨y, hy, hr⟩ := hN
      have hz : y ∈ ⋃ p ∈ associatedPrimes R N, (p : Set R) :=
        mem_iUnion₂.mpr ⟨P, hP, hIP hy⟩
      rw [biUnion_associatedPrimes_eq_compl_regular] at hz
      exact hz hr
  have hsub : ¬ (I : Set R) ⊆ ⋃ P ∈ S, (P : Set R) := by
    intro h
    obtain ⟨P, hP, hIP⟩ :=
      (Ideal.subset_union_prime_finite hS (f := id) ⊥ ⊥ (fun P hP _ _ ↦ hp P hP)).mp h
    exact havoid P hP hIP
  obtain ⟨z, hz, hz'⟩ := not_subset.mp hsub
  refine ⟨z, hz, ?_, ?_⟩
  · by_contra h
    have hmem : z ∈ ⋃ p ∈ associatedPrimes R M, (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]
      exact h
    obtain ⟨P, hP, hzP⟩ := mem_iUnion₂.mp hmem
    exact hz' (mem_iUnion₂.mpr ⟨P, Or.inl hP, hzP⟩)
  · by_contra h
    have hmem : z ∈ ⋃ p ∈ associatedPrimes R N, (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular]
      exact h
    obtain ⟨P, hP, hzP⟩ := mem_iUnion₂.mp hmem
    exact hz' (mem_iUnion₂.mpr ⟨P, Or.inr hP, hzP⟩)

end WeilConjectures.PoincareDuality.TraceFK

end
