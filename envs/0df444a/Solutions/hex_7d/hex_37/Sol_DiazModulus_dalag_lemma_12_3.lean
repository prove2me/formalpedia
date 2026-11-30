-- Prove2me | solution 1 for DiazModulus.dalag_lemma_12_3
-- status  : ACCEPTED   (prove)
-- author  : @carlok
-- created : 2026-11-30T06:48:30.850062+00:00
-- url     : https://prove2.me/submissions/5578bad8-9e3d-487e-9232-2ac0fa389110

import Mathlib
import Definitions.hex_38.hex_06.Def_DiazModulus
import Theorems.hex_88.hex_84.Thm_DiazModulus_dalag_prop_12_13_i_ii_span

open Complex ComplexConjugate

/-! # DALAG Lemma 12.3

Let `E` be a `k`-subspace of a field `K ⊇ k`. Three conditions are equivalent: (i) `E` is spanned by a family of
elements algebraically independent over `k`; (ii) every finite `k`-linearly independent family in `E` is
algebraically independent over `k`; (iii) for every subspace `E' ≤ E` and every `x ∈ E` outside `E'`, `x` is
transcendental over the field `k(E')`.

(i) ⇒ (ii): `1` is not in the span of an algebraically independent family (a relation `1 = Σ cᵢ bᵢ` is a polynomial
relation with constant term `-1`), so a `k`-free family `x` in `E` stays `k`-free after `1` is put in front, and the
affine form of the statement for `span(1, b)` makes `x` algebraically independent.
(ii) ⇒ (iii): choose a `k`-basis `B` of `E'`; `x ∉ E'` makes `B ∪ {x}` a `k`-free subset of `E`, algebraically
independent by (ii) applied to its finite subsets; so `x` is transcendental over `k[B]`, and `E' = span B ⊆ k[B]`.
(iii) ⇒ (i): take a `k`-basis `B` of `E`; a finite `t ⊆ B` and `a ∈ B ∖ t` give `a ∉ span t`, so by (iii) `a` is
transcendental over `k(span t)`, hence over `k[t]`; adding one element at a time, `B` is algebraically
independent. -/

universe u v

namespace RC12_L123
open DiazModulus

/-- `1` is not in the `k`-span of an algebraically independent family. -/
theorem one_notMem_span {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K] {ι : Type*}
    (b : ι → K) (hb : AlgebraicIndependent k b) : (1 : K) ∉ Submodule.span k (Set.range b) := by
  intro h
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 h
  have hP : MvPolynomial.aeval b
      ((c.sum fun i a => MvPolynomial.C a * MvPolynomial.X i) - 1) = 0 := by
    rw [map_sub, map_one, ← hc, Finsupp.sum, Finsupp.sum, map_sum]
    simp [Algebra.smul_def]
  have h0 := congrArg MvPolynomial.constantCoeff (algebraicIndependent_iff.1 hb _ hP)
  simp [Finsupp.sum] at h0

/-- Every `k`-free subset of `E` is algebraically independent, under (ii). -/
theorem algIndep_of_subset {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    (E : Submodule k K)
    (hii : ∀ (n : ℕ) (x : Fin n → K), (∀ i, x i ∈ E) → LinearIndependent k x → AlgebraicIndependent k x)
    (S : Set K) (hSE : S ⊆ E) (hS : LinearIndepOn k id S) :
    AlgebraicIndependent k ((↑) : S → K) := by
  refine algebraicIndependent_of_finite S fun t htS htfin => ?_
  have : Finite t := htfin.to_subtype
  let eqv := Finite.equivFin t
  let y : Fin (Nat.card t) → K := fun i => (eqv.symm i : K)
  have hyli : LinearIndependent k y :=
    LinearIndependent.comp (ι' := Fin (Nat.card t)) (hS.mono htS) eqv.symm eqv.symm.injective
  have hy := hii _ y (fun i => hSE (htS (eqv.symm i).2)) hyli
  convert hy.comp eqv eqv.injective using 1
  funext z; simp only [y, Function.comp_apply, Equiv.symm_apply_apply]

end RC12_L123

open DiazModulus RC12_L123 in
theorem solution {k : Type u} {K : Type v} [Field k] [Field K] [Algebra k K]
    (E : Submodule k K) :
    List.TFAE
      [∃ (ι : Type v) (b : ι → K), AlgebraicIndependent k b ∧ Submodule.span k (Set.range b) = E,
        ∀ (n : ℕ) (x : Fin n → K), (∀ i, x i ∈ E) → LinearIndependent k x → AlgebraicIndependent k x,
        ∀ E' : Submodule k K, E' ≤ E → ∀ x ∈ E, x ∉ E' →
          Transcendental (IntermediateField.adjoin k (E' : Set K)) x] := by
  classical
  tfae_have 1 → 2 := by
    rintro ⟨ι, b, hb, rfl⟩ n x hxE hx
    have h1 : (1 : K) ∉ Submodule.span k (Set.range x) := fun h =>
      one_notMem_span b hb (Submodule.span_le.2 (Set.range_subset_iff.2 hxE) h)
    exact DiazModulus.dalag_prop_12_13_i_ii_span b hb x
      (fun i => Submodule.span_mono (Set.subset_insert _ _) (hxE i))
      (linearIndependent_finCons.2 ⟨hx, h1⟩)
  tfae_have 2 → 3 := by
    intro hii E' hE' x hxE hxE'
    obtain ⟨B, hBE', hBspan, hBli⟩ := exists_linearIndependent k (E' : Set K)
    rw [Submodule.span_eq] at hBspan
    have hxB : x ∉ B := fun h => hxE' (hBE' h)
    have hSli : LinearIndepOn k id (insert x B) :=
      (linearIndepOn_insert hxB).2 ⟨hBli, by simpa [hBspan] using hxE'⟩
    have hSalg := algIndep_of_subset E hii (insert x B)
      (Set.insert_subset hxE (hBE'.trans hE')) hSli
    have htr := hSalg.transcendental_adjoin (s := {t : ↥(insert x B) | t ≠ ⟨x, Set.mem_insert _ _⟩})
      (i := ⟨x, Set.mem_insert _ _⟩) (by simp)
    rw [IntermediateField.transcendental_adjoin_iff]
    refine Transcendental.of_tower_top_of_subalgebra_le ?_ htr
    rw [Algebra.adjoin_le_iff]
    intro z hz
    have hspan : Submodule.span k B ≤ Subalgebra.toSubmodule (Algebra.adjoin k
        (((↑) : ↥(insert x B) → K) '' {t : ↥(insert x B) | t ≠ ⟨x, Set.mem_insert _ _⟩})) := by
      rw [Submodule.span_le]
      intro w hw
      refine Algebra.subset_adjoin ⟨⟨w, Set.mem_insert_of_mem _ hw⟩, fun h => hxB ?_, rfl⟩
      have := congrArg Subtype.val h
      simp only at this
      exact this ▸ hw
    exact hspan (hBspan ▸ hz)
  tfae_have 3 → 1 := by
    intro hiii
    obtain ⟨B, hBE, hBspan, hBli⟩ := exists_linearIndependent k (E : Set K)
    rw [Submodule.span_eq] at hBspan
    refine ⟨↥B, (↑), ?_, by rw [Subtype.range_coe]; exact hBspan⟩
    refine algebraicIndependent_of_finite' B (algebraMap k K).injective fun t htB _ _ a haB hat => ?_
    have hBli' : LinearIndepOn k id B := hBli
    have hli : LinearIndepOn k id (insert a t) := hBli'.mono (Set.insert_subset haB htB)
    have hat' : a ∉ Submodule.span k t := by
      simpa using ((linearIndepOn_insert hat).1 hli).2
    have h := hiii (Submodule.span k t) (Submodule.span_le.2 (htB.trans hBE)) a (hBE haB) hat'
    rw [IntermediateField.transcendental_adjoin_iff] at h
    exact Transcendental.of_tower_top_of_subalgebra_le (Algebra.adjoin_mono Submodule.subset_span) h
  tfae_finish
