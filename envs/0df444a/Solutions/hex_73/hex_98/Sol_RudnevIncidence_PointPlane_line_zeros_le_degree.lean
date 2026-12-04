-- Prove2me | solution 1 for RudnevIncidence.PointPlane.line_zeros_le_degree
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T12:07:06.886126+00:00
-- url     : https://prove2.me/submissions/e26e242c-b101-4f01-b043-f38376ba5de4

import Mathlib
import Definitions.hex_f5.hex_88.Def_RudnevIncidence_PointPlane_Setting

/-!
Pick `a ∈ W` with `Q(a) ≠ 0` and `v ∈ W \ span{a}`, so `W = span{a, v}`.
`h(T) = Q(T a + v)` is a polynomial of degree `≤ d` whose coefficient of `T^d` is `Q(a) ≠ 0`.
A zero `x ∈ S` is `α a + β v` with `β ≠ 0` (else `Q(x) = α^d Q(a) ≠ 0`), so `x = [t a + v]` with
`t = α/β` a root of `h`. Hence `|S| ≤ #roots(h) ≤ d`.
-/

open Classical Projectivization
open scoped LinearAlgebra.Projectivization

namespace RudnevLineZeros

variable {F : Type*} [Field F]

open Polynomial in
lemma prod_lin (a b : Fin 4 → F) (m : Fin 4 → ℕ) (s : Finset (Fin 4)) :
    (∏ i ∈ s, (C (a i) * X + C (b i)) ^ m i).natDegree ≤ ∑ i ∈ s, m i ∧
    (∏ i ∈ s, (C (a i) * X + C (b i)) ^ m i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, a i ^ m i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hl : (C (a j) * X + C (b j)).natDegree ≤ 1 := by compute_degree
    have hp : ((C (a j) * X + C (b j)) ^ m j).natDegree ≤ m j := by
      simpa using natDegree_pow_le_of_le (m j) hl
    refine ⟨natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    have := coeff_pow_of_natDegree_le (m := m j) hl
    rw [mul_one] at this
    rw [this]
    simp [coeff_C]

lemma hdeg {Q : MvPolynomial (Fin 4) F} {d : ℕ} (hQ : Q.IsHomogeneous d) :
    ∀ m ∈ Q.support, ∑ i, m i = d := fun m hm => by
  rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply, ← hQ.degree_eq_sum_deg_support hm]

open Polynomial in
lemma key (Q : MvPolynomial (Fin 4) F) (d : ℕ) (hQ : Q.IsHomogeneous d) (a b : Fin 4 → F) :
    (MvPolynomial.aeval (fun i => C (a i) * X + C (b i)) Q).natDegree ≤ d ∧
    (MvPolynomial.aeval (fun i => C (a i) * X + C (b i)) Q).coeff d = MvPolynomial.eval a Q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq']
  constructor
  · refine natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [← hdeg hQ m hm]
    exact (prod_lin a b m Finset.univ).1
  · rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Polynomial.algebraMap_apply, coeff_C_mul, ← hdeg hQ m hm, (prod_lin a b m Finset.univ).2]
    rfl

lemma eval_smul_hom {Q : MvPolynomial (Fin 4) F} {d : ℕ} (hQ : Q.IsHomogeneous d) (c : F)
    (w : Fin 4 → F) : MvPolynomial.eval (c • w) Q = c ^ d * MvPolynomial.eval w Q := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg hQ m hm]
  ring

open Polynomial in
lemma eval_aeval (Q : MvPolynomial (Fin 4) F) (a b : Fin 4 → F) (t : F) :
    (MvPolynomial.aeval (fun i => C (a i) * X + C (b i)) Q).eval t =
      MvPolynomial.eval (t • a + b) Q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.polynomial_eval_eval₂]
  have : (evalRingHom t).comp (algebraMap F F[X]) = RingHom.id F := by ext; simp
  rw [this]
  change MvPolynomial.eval₂ (RingHom.id F) _ Q = MvPolynomial.eval₂ (RingHom.id F) _ Q
  congr 1
  funext s
  simp only [eval_add, eval_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

end RudnevLineZeros

open RudnevLineZeros in
theorem solution {F : Type*} [Field F] (Q : MvPolynomial (Fin 4) F) (d : ℕ)
    (hQ : Q.IsHomogeneous d) (W : Submodule F (Fin 4 → F)) (hW : Module.finrank F W = 2)
    (hnot : ∃ w ∈ W, MvPolynomial.eval w Q ≠ 0) (S : Finset (ℙ F (Fin 4 → F)))
    (hS : ∀ x ∈ S, x.rep ∈ W ∧ MvPolynomial.eval x.rep Q = 0) :
    S.card ≤ d := by
  obtain ⟨a, haW, ha⟩ := hnot
  by_cases ha0 : a = 0
  · subst ha0
    have hc' : MvPolynomial.constantCoeff Q ≠ 0 := by simpa using ha
    have hc : Q.coeff 0 ≠ 0 := by rwa [MvPolynomial.constantCoeff_eq] at hc'
    have hd : d = 0 := by simpa using (hQ hc).symm
    subst hd
    have hQC : Q = MvPolynomial.C (Q.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hQ.totalDegree_le)
    have hSe : S = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      have h0 := (hS x hx).2
      rw [hQC] at h0
      simp at h0
      exact hc h0
    simp [hSe]
  have hspan_ne : Submodule.span F {a} ≠ W := by
    intro h
    have h1 : Module.finrank F (Submodule.span F {a}) = 1 := finrank_span_singleton ha0
    rw [h, hW] at h1
    norm_num at h1
  obtain ⟨v, hvW, hv⟩ : ∃ v ∈ W, v ∉ Submodule.span F {a} := by
    by_contra h
    push Not at h
    exact hspan_ne (le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 haW)
      (fun x hx => h x hx))
  have hind : LinearIndependent F ![a, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right ha0, rfl⟩
    · exfalso
      apply hv
      have : v = (-(t⁻¹ * s)) • a := by
        have h2 : t • v = -(s • a) := eq_neg_of_add_eq_zero_right hst
        calc v = t⁻¹ • (t • v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
          _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  have hWeq : Submodule.span F {a, v} = W := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact haW
      · exact hvW
    · rw [hW]
      have := finrank_span_eq_card hind
      rwa [Matrix.range_cons_cons_empty] at this
  obtain ⟨hdg, hcoeff⟩ := key Q d hQ a v
  set p := MvPolynomial.aeval (fun i => Polynomial.C (a i) * Polynomial.X + Polynomial.C (v i)) Q
    with hp
  have hpne : p ≠ 0 := by
    intro h0
    apply ha
    rw [← hcoeff, h0, Polynomial.coeff_zero]
  have hlin : ∀ t : F, t • a + v ≠ 0 := by
    intro t h0
    apply hv
    rw [show v = (-t) • a by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right h0]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self a)
  have hsub : S ⊆ p.roots.toFinset.image (fun t => Projectivization.mk F (t • a + v) (hlin t)) := by
    intro x hx
    obtain ⟨hxW, hx0⟩ := hS x hx
    rw [← hWeq] at hxW
    obtain ⟨α, β, hab⟩ := Submodule.mem_span_pair.1 hxW
    have hβ : β ≠ 0 := by
      intro hβ
      subst hβ
      rw [zero_smul, add_zero] at hab
      have hα : α ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hab
        exact x.rep_nonzero hab.symm
      rw [← hab, eval_smul_hom hQ] at hx0
      exact mul_ne_zero (pow_ne_zero _ hα) ha hx0
    have hrep : (β⁻¹ * α) • a + v = β⁻¹ • x.rep := by
      rw [← hab, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hβ, one_smul]
    rw [Finset.mem_image]
    refine ⟨β⁻¹ * α, ?_, ?_⟩
    · rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne, Polynomial.IsRoot, hp, eval_aeval,
        hrep, eval_smul_hom hQ, hx0, mul_zero]
    · conv_rhs => rw [← Projectivization.mk_rep x]
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨β⁻¹, hrep.symm⟩
  calc S.card ≤ _ := Finset.card_le_card hsub
    _ ≤ p.roots.toFinset.card := Finset.card_image_le
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ d := hdg
