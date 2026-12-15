-- Prove2me | solution 1 for AugmentedRank.mem_sqfreeIdeal_pow_iff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:24:52.976461+00:00
-- url     : https://prove2.me/submissions/2149f84b-d43c-44d2-ac6b-727d72e314b1

import Mathlib
import Definitions.hex_1a.hex_4a.Def_AR_Ideal

section
open Finset MvPolynomial Pointwise

namespace AugmentedRank

variable {n : ℕ} {K : Type*} [Field K]

@[simp] lemma coe_indF (e : Finset (Fin n)) : ⇑(indF e) = ind e := by simp [indF]

lemma image_monomial_mul (A B : Set (Fin n →₀ ℕ)) :
    (fun s => monomial s (1 : K)) '' A * (fun s => monomial s (1 : K)) '' B =
      (fun s => monomial s (1 : K)) '' (A + B) := by
  ext f
  simp only [Set.mem_mul, Set.mem_image, Set.mem_add]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by simp [monomial_mul]⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, by simp [monomial_mul]⟩

lemma prodExps_succ (E : Finset (Finset (Fin n))) (t : ℕ) :
    prodExps E (t + 1) = prodExps E t + indF '' (E : Set (Finset (Fin n))) := by
  ext g
  simp only [prodExps, Set.mem_add, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨P, hP, hc, hg⟩
    obtain ⟨e, he⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card P)
    rw [← Multiset.cons_erase he] at hc hg
    refine ⟨Finsupp.equivFunOnFinite.symm ((P.erase e).map ind).sum,
      ⟨P.erase e, fun x hx => hP x (Multiset.mem_of_mem_erase hx), by simpa using hc, by simp⟩,
      indF e, ⟨e, hP e he, rfl⟩, ?_⟩
    ext i
    have := congrFun hg i
    simp only [Multiset.map_cons, Multiset.sum_cons] at this
    simp [this, add_comm]
  · rintro ⟨a, ⟨P, hP, hc, ha⟩, _, ⟨e, he, rfl⟩, rfl⟩
    refine ⟨e ::ₘ P, fun x hx => ?_, by simp [hc], ?_⟩
    · rcases Multiset.mem_cons.1 hx with rfl | h
      exacts [he, hP x h]
    · rw [Finsupp.coe_add, ha]; simp [add_comm]

variable (K) in
lemma sqfreeIdeal_pow (E : Finset (Finset (Fin n))) (t : ℕ) :
    sqfreeIdeal K E ^ t = Ideal.span ((fun s => monomial s (1 : K)) '' prodExps E t) := by
  induction t with
  | zero =>
    have : prodExps E 0 = {0} := by
      ext g; simp only [prodExps, Multiset.card_eq_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨P, -, rfl, hg⟩; ext i; simpa using congrFun hg i
      · rintro rfl; exact ⟨0, by simp, rfl, by simp⟩
    rw [pow_zero, this, Set.image_singleton, Ideal.one_eq_top]
    simp
  | succ t ih =>
    rw [pow_succ, ih, sqfreeIdeal, Ideal.span_mul_span', image_monomial_mul, prodExps_succ]

lemma mem_span_image_monomial_iff {G : Set (Fin n →₀ ℕ)} {f : MvPolynomial (Fin n) K} :
    f ∈ Ideal.span ((fun s => monomial s (1 : K)) '' G) ↔ ∀ s ∈ f.support, ∃ g ∈ G, g ≤ s :=
  mem_ideal_span_monomial_image

end AugmentedRank
end

open Finset MvPolynomial Pointwise
open AugmentedRank
variable {n : ℕ} {K : Type*} [Field K]
theorem solution {E : Finset (Finset (Fin n))} {t : ℕ}
    {f : MvPolynomial (Fin n) K} :
    f ∈ sqfreeIdeal K E ^ t ↔ ∀ s ∈ f.support, PowMem E t s := by
  rw [sqfreeIdeal_pow, mem_span_image_monomial_iff]
  refine forall₂_congr fun s _ => ⟨?_, ?_⟩
  · rintro ⟨g, ⟨P, hP, hc, hg⟩, hgs⟩
    exact ⟨P, hP, hc, hg ▸ fun i => hgs i⟩
  · rintro ⟨P, hP, hc, hs⟩
    exact ⟨Finsupp.equivFunOnFinite.symm (P.map ind).sum, ⟨P, hP, hc, by simp⟩,
      fun i => by simpa using hs i⟩
