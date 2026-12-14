-- Prove2me | solution 1 for POLY.Polynomial.exists_forall_eval_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:42:01.128839+00:00
-- url     : https://prove2.me/submissions/fa7527e0-c4d3-4c59-b0d9-a0561209e7b6

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.NumberTheory.NumberField.House
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Definitions.hex_40.hex_37.Def_FourCubesMinimum_POLY_Irreducibility_HilbertResolvent
import Definitions.hex_e4.hex_8e.Def_FourCubesMinimum_POLY_Irreducibility_HilbertIntegral
import Theorems.hex_31.hex_9b.Thm_POLY_Polynomial_exists_forall_sub_sum_mem_pow
import Theorems.hex_18.hex_67.Thm_POLY_exists_degree_lt_forall_eval_eq
import Theorems.hex_30.hex_7d.Thm_POLY_exists_isMaximal_notMem_lt_absNorm
import Theorems.hex_f5.hex_e6.Thm_POLY_house_le_of_eval_map_evalRingHom_eq_zero

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
-/



/-!
# Hensel lifting along a parameter

Algebraic tools for the `𝔭`-adic proof of Hilbert's irreducibility theorem
(`POLY.Irreducibility.HilbertIntegral`).

Let `O` be a commutative ring, `𝔭` a maximal ideal of `O`, `G(t, y) ∈ O[t][y]`, and `r` a simple
root of `G(t₁, y)` modulo `𝔭`. Newton's iteration in the ring `O[u]` with respect to the ideal
`(𝔭, u)` produces a polynomial `B(u)` with `G(t₁ + u, B(u)) ≡ 0` modulo `(𝔭, u)^K`. For
`q ∈ 𝔭` and `s ∈ O` the root `μ` of `G(t₁ + q s, y)` with `μ ≡ r (mod 𝔭)` is therefore congruent
modulo `𝔭^K` to `B(q s) ≡ ∑_{k < K} b_k q^k s^k`, a polynomial of degree less than `K` in `s`.
A matrix whose last column is congruent modulo an ideal to a combination of the other columns
has its determinant in that ideal.

## Main results

* `POLY.Polynomial.exists_sub_mem_and_eval_mem_pow`: Newton's iteration modulo powers of an
  ideal.
* `POLY.Polynomial.sub_mem_pow_of_eval_mem_pow`: uniqueness of a simple root modulo `𝔭^n`.
* `POLY.Polynomial.exists_forall_eval_mem_pow`: Newton's iteration along a parameter.
* `POLY.Polynomial.exists_forall_sub_sum_mem_pow`: the roots of `G(t₁ + q s, y)` in the residue
  class of a simple root of `G(t₁, y)` modulo `𝔭` are congruent modulo `𝔭^K` to the values of a
  polynomial of degree less than `K` in `s`.
* `POLY.Matrix.det_mem_of_forall_sub_sum_mem`: the determinant criterion.
-/


open Polynomial
open scoped Matrix

namespace POLY

namespace Polynomial









/-- Evaluation at `t₁ + q s` agrees with evaluation at `t₁` modulo an ideal containing `q`. -/
private theorem map_map_evalRingHom_add_mul {R : Type*} [CommRing R] {P : Ideal R} {q : R} (hq : q ∈ P)
    (G : R[X][X]) (t₁ s : R) :
    (G.map (evalRingHom (t₁ + q * s))).map (Ideal.Quotient.mk P) =
      (G.map (evalRingHom t₁)).map (Ideal.Quotient.mk P) := by
  rw [map_map, map_map]
  congr 1
  refine _root_.Polynomial.ringHom_ext (fun a ↦ by simp) ?_
  simp only [RingHom.comp_apply, coe_evalRingHom, eval_X]
  rw [Ideal.Quotient.eq, add_sub_cancel_left]
  exact P.mul_mem_right s hq





end Polynomial

namespace Matrix



end Matrix

end POLY

end

section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/




/-!
# Hilbert's irreducibility theorem: the `𝔭`-adic argument

Let `K` be a number field with ring of integers `𝓞 K`, and let `G ∈ 𝓞 K[t][y]` be monic in `y`,
separable over `K(t)`, without a root in `K[t]`. Then some specialization `G(n, y)`, `n ∈ ℤ`, has
no root in `𝓞 K`. Together with the resolvent reduction
(`POLY.Polynomial.exists_monic_separable_resolvent`) this gives Hilbert's irreducibility theorem
for one specialization: a monic irreducible `F ∈ K[t][x]` has an irreducible specialization
`F(t₀, x)` at some integer `t₀`. The rest of Hilbert's theorem (arithmetic progressions, several
parameters and variables) is derived from this in `POLY.Irreducibility.Hilbert`.

The proof is a `𝔭`-adic variant of Dörge's argument (Prasolov, pp. 65–68). Choose `t₁ ∈ ℤ` at
which the resultant of `G` and `∂G/∂y` does not vanish, and a prime `𝔭` of large norm `q` not
dividing its value. Suppose that `G(t₁ + q s, y)` has a root `μ_s ∈ 𝓞 K` for every `s < L`.
Modulo `𝔭` the root `μ_s` is a simple root of `G(t₁, y)`; by the pigeonhole principle many `s`
share the residue class. Within a class, Hensel lifting along the parameter
(`POLY.Polynomial.exists_forall_sub_sum_mem_pow`) gives `μ_s ≡ c(s) (mod 𝔭^m)` for a polynomial
`c` of degree less than `m`. Hence for any `m + 1` points of the class the determinant `Δ` of the
matrix with rows `(1, s, …, s^(m-1), μ_s)` lies in `𝔭^m`, so its norm is divisible by `q^m`,
while the house of `Δ` is `O(q^D)` with `D` independent of `q`. For `m > [K : ℚ] D` and `q`
large this forces `Δ = 0`: all points of the class lie on one polynomial `P` of degree less than
`m`, and then `G(t, P((t - t₁)/q))` has more roots than its degree, so `P((t - t₁)/q)` is a root
of `G` in `K[t]`.

## Main results

* `POLY.house_det_le`: the house of a determinant with bounded columns.
* `POLY.house_le_of_monic_of_eval_eq_zero`: Cauchy's bound for the house of a root.
* `POLY.exists_isMaximal_notMem_lt_absNorm`: maximal ideals of large norm avoiding an element.
* `POLY.det_eq_zero_of_sub_sum_mem_pow`: the vanishing of the determinant `Δ`.
* `POLY.exists_degree_lt_forall_eval_eq`: the points of one residue class lie on one polynomial.
* `POLY.Polynomial.exists_forall_eval_ne_zero`: the root version stated above.
* `POLY.Polynomial.exists_map_eq_scaleRoots`: clearing denominators of a monic polynomial.
* `POLY.Polynomial.exists_irreducible_map_evalRingHom`: Hilbert's irreducibility theorem for one
  specialization.

## References

* V. V. Prasolov, *Polynomials*, Springer (2004), Theorem 2.4.1, p. 65, with Dörge's proof on
  pp. 65–68 (the archimedean form of the argument: divided differences of a branch of the
  algebraic function at integer points).
* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 1.9, Lemma 2, p. 77 (the resolvent reduction).
-/


open Polynomial NumberField

namespace POLY

namespace Polynomial



/-- A degree bound for the value of a polynomial over `R[X]` at a polynomial. -/
private theorem natDegree_eval_le {R : Type*} [CommRing R] (G : R[X][X]) (P : R[X]) {D m : ℕ}
    (hD : ∀ i, (G.coeff i).natDegree ≤ D) (hP : P.natDegree ≤ m) :
    (G.eval P).natDegree ≤ D + G.natDegree * m := by
  rw [eval_eq_sum_range]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
  have hi : i ≤ G.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  refine natDegree_mul_le.trans (add_le_add (hD i) ?_)
  exact natDegree_pow_le.trans ((Nat.mul_le_mul hi hP))

/-- A resultant certificate for separability: a monic `G` of positive degree that is separable
after a ring homomorphism to a field of characteristic zero satisfies `G U + G' V = ρ` for some
`U`, `V` and a nonzero constant `ρ`. -/
private theorem exists_mul_add_mul_eq_C {R F : Type*} [CommRing R] [Field F] [CharZero F]
    (φ : R →+* F) {G : R[X]} (hm : G.Monic) (hd : G.natDegree ≠ 0) (hsep : (G.map φ).Separable) :
    ∃ ρ : R, ρ ≠ 0 ∧ ∃ U V : R[X], G * U + derivative G * V = C ρ := by
  obtain ⟨U, V, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G)
    (m := G.natDegree) (n := G.natDegree - 1) le_rfl (natDegree_derivative_le G) (Or.inl hd)
  refine ⟨_, fun h0 ↦ ?_, U, V, h⟩
  have h1 := resultant_map_map G (derivative G) G.natDegree (G.natDegree - 1) φ
  rw [h0, map_zero, ← derivative_map] at h1
  have hdeg : (G.map φ).natDegree = G.natDegree := hm.natDegree_map φ
  have h2 := resultant_ne_zero (G.map φ) (derivative (G.map φ)) hsep
  rw [natDegree_derivative, hdeg] at h2
  exact h2 h1

end Polynomial

section NumberField

variable {K : Type*} [Field K] [NumberField K]

























end NumberField


namespace Polynomial

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The coefficients of a polynomial over `R[X]` have bounded degree. -/
private theorem exists_forall_natDegree_coeff_le {R : Type*} [Semiring R] (G : R[X][X]) :
    ∃ D, ∀ i, (G.coeff i).natDegree ≤ D := by
  refine ⟨(Finset.range (G.natDegree + 1)).sup fun i ↦ (G.coeff i).natDegree, fun i ↦ ?_⟩
  by_cases hi : i ≤ G.natDegree
  · exact Finset.le_sup (f := fun i ↦ (G.coeff i).natDegree)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  · simp [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]



private theorem coeffHouseSum_nonneg (G : (𝓞 K)[X][X]) (D : ℕ) : 0 ≤ coeffHouseSum G D :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ house_nonneg _

/-- The choice of the base point `t₁` and the prime `𝔭`: every root of `G(t₁, y)` modulo `𝔭` is
simple, and the norm of `𝔭` exceeds a prescribed bound depending on `t₁`. -/
private theorem exists_int_isMaximal {G : (𝓞 K)[X][X]} (hm : G.Monic) (hd : G.natDegree ≠ 0)
    (hsep : ((G.map (mapRingHom (algebraMap (𝓞 K) K))).map
      (algebraMap K[X] (FractionRing K[X]))).Separable) (C : ℤ → ℝ) :
    ∃ t₁ : ℤ, ∃ P : Ideal (𝓞 K), P.IsMaximal ∧ C t₁ < Ideal.absNorm P ∧
      ∀ r : 𝓞 K, (G.map (evalRingHom (t₁ : 𝓞 K))).eval r ∈ P →
        (G.derivative.map (evalRingHom (t₁ : 𝓞 K))).eval r ∉ P := by
  obtain ⟨ρ, hρ, U, V, hUV⟩ := exists_mul_add_mul_eq_C
    ((algebraMap K[X] (FractionRing K[X])).comp (mapRingHom (algebraMap (𝓞 K) K))) hm hd
    (by rwa [← map_map])
  obtain ⟨t₁, ht₁⟩ : ∃ t : ℤ, ρ.eval (t : 𝓞 K) ≠ 0 := by
    by_contra! h
    exact hρ (eq_zero_of_infinite_isRoot ρ
      (Set.infinite_of_injective_forall_mem Int.cast_injective h))
  obtain ⟨P, hP, hρP, hq⟩ := POLY.exists_isMaximal_notMem_lt_absNorm ht₁ (C t₁)
  refine ⟨t₁, P, hP, hq, fun r hr h ↦ hρP ?_⟩
  have := congrArg (fun F ↦ (F.map (evalRingHom (t₁ : 𝓞 K))).eval r) hUV
  simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, map_C, eval_C,
    coe_evalRingHom] at this
  rw [← this]
  exact P.add_mem (P.mul_mem_right _ hr) (P.mul_mem_right _ h)

omit [NumberField K] in
open scoped Classical in
/-- **The pigeonhole step.** If `μ_s` is a root of `G(t₁ + q s, y)` for every `s` and `q ∈ 𝔭`,
then some root `r` of `G(t₁, y)` modulo `𝔭` is congruent to `μ_s` for more than `B` values
`s < d B + 1`, `d = deg_y G`. -/
private theorem exists_lt_card_filter {G : (𝓞 K)[X][X]} (hm : G.Monic) {P : Ideal (𝓞 K)}
    [P.IsMaximal] {t₁ q : 𝓞 K} (hq : q ∈ P) (μ : ℕ → 𝓞 K)
    (hμ : ∀ s : ℕ, (G.map (evalRingHom (t₁ + q * s))).eval (μ s) = 0) (B : ℕ) :
    ∃ r : 𝓞 K, (G.map (evalRingHom t₁)).eval r ∈ P ∧
      B < ((Finset.range (G.natDegree * B + 1)).filter fun s ↦ μ s - r ∈ P).card := by
  set π := Ideal.Quotient.mk P
  set G₁ := G.map (evalRingHom t₁)
  have hG₁ : G₁.map π ≠ 0 := ((hm.map _).map _).ne_zero
  have hf : ∀ s ∈ Finset.range (G.natDegree * B + 1), π (μ s) ∈ (G₁.map π).roots.toFinset :=
    fun s _ ↦ by
      rw [Multiset.mem_toFinset, mem_roots hG₁, IsRoot,
        ← POLY.Polynomial.map_map_evalRingHom_add_mul hq G _ s, eval_map, eval₂_hom, hμ, map_zero]
  have hcard : (G₁.map π).roots.toFinset.card * B < (Finset.range (G.natDegree * B + 1)).card := by
    have h1 : (G₁.map π).roots.toFinset.card ≤ G.natDegree :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
        (natDegree_map_le.trans (hm.natDegree_map _).le))
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ h1)
  obtain ⟨y, hy, hS⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf hcard
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨r, ?_, ?_⟩
  · rw [Multiset.mem_toFinset, mem_roots hG₁, IsRoot, eval_map, eval₂_hom] at hy
    exact Ideal.Quotient.eq_zero_iff_mem.1 hy
  · convert hS using 3
    exact Ideal.Quotient.eq.symm

/-- **The archimedean bound.** A root `μ` of `G(t₁ + q s, y)` with `s < L` and `q ≥ 1` has house
at most `(A + 1) (|t₁| + L + 1)^D q^D`. -/
private theorem house_le_of_lt {G : (𝓞 K)[X][X]} (hm : G.Monic) {D : ℕ}
    (hD : ∀ i, (G.coeff i).natDegree ≤ D) (t₁ : ℤ) {q L s : ℕ} (hq : 1 ≤ q) (hs : s < L)
    {μ : 𝓞 K} (hμ : (G.map (evalRingHom ((t₁ + q * s : ℤ) : 𝓞 K))).eval μ = 0) :
    house (algebraMap (𝓞 K) K μ) ≤
      (coeffHouseSum G D + 1) * (|(t₁ : ℝ)| + L + 1) ^ D * (q : ℝ) ^ D := by
  have h1 := POLY.house_le_of_eval_map_evalRingHom_eq_zero hm hD _ hμ
  have hA := coeffHouseSum_nonneg G D
  have hs : (s : ℝ) < L := by exact_mod_cast hs
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn : |((t₁ + q * s : ℤ) : ℝ)| + 1 ≤ (|(t₁ : ℝ)| + L + 1) * q := by
    push_cast
    have := abs_add_le (t₁ : ℝ) ((q : ℝ) * s)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ q * s)] at this
    nlinarith [abs_nonneg (t₁ : ℝ)]
  have hn1 : (1 : ℝ) ≤ (|((t₁ + q * s : ℤ) : ℝ)| + 1) ^ D :=
    one_le_pow₀ (le_add_of_nonneg_left (abs_nonneg _))
  calc _ ≤ coeffHouseSum G D * (|((t₁ + q * s : ℤ) : ℝ)| + 1) ^ D + 1 := h1
    _ ≤ (coeffHouseSum G D + 1) * (|((t₁ + q * s : ℤ) : ℝ)| + 1) ^ D := by nlinarith
    _ ≤ (coeffHouseSum G D + 1) * ((|(t₁ : ℝ)| + L + 1) * q) ^ D := by gcongr
    _ = _ := by rw [mul_pow, ← mul_assoc]

/-- The final inequality: if `C^e < q`, then `(C q^D)^e < q^(e D + 1)`. -/
private theorem mul_pow_pow_lt {C q : ℝ} {D e : ℕ} (hq : C ^ e < q) (hq0 : 0 < q) :
    (C * q ^ D) ^ e < q ^ (e * D + 1) := by
  rw [mul_pow, ← pow_mul, pow_succ, mul_comm D e, mul_comm (C ^ e)]
  exact mul_lt_mul_of_pos_left hq (pow_pos hq0 _)

/-- **The conclusion.** If a polynomial `Q` of degree less than `m` takes the values `μ_s` at
more than `D + d m` natural numbers `s`, where `μ_s` is a root of `G(t₁ + q s, y)`, then
`Q((t - t₁)/q)` is a root of `G` in `K[t]`. -/
private theorem eval_comp_eq_zero {G : (𝓞 K)[X][X]} (hm : G.Monic) {D : ℕ}
    (hD : ∀ i, (G.coeff i).natDegree ≤ D) (t₁ : ℤ) {q m : ℕ} (hq : q ≠ 0) {S : Finset ℕ}
    (hS : D + G.natDegree * m < S.card) {Q : K[X]} (hQ : Q.degree < m) (μ : ℕ → 𝓞 K)
    (hμ : ∀ s ∈ S, (G.map (evalRingHom ((t₁ + q * s : ℤ) : 𝓞 K))).eval (μ s) = 0)
    (hQS : ∀ s ∈ S, Q.eval (s : K) = algebraMap (𝓞 K) K (μ s)) :
    (G.map (mapRingHom (algebraMap (𝓞 K) K))).eval
      (Q.comp (C (q : K)⁻¹ * (X - C (t₁ : K)))) = 0 := by
  classical
  set GK := G.map (mapRingHom (algebraMap (𝓞 K) K))
  set Q' := Q.comp (C (q : K)⁻¹ * (X - C (t₁ : K)))
  have hq' : (q : K) ≠ 0 := by exact_mod_cast hq
  have hinj : Function.Injective fun s : ℕ ↦ ((t₁ + q * s : ℤ) : K) := fun a b hab ↦ by
    simpa [hq'] using hab
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
    (S.image fun s : ℕ ↦ ((t₁ + q * s : ℤ) : K)) (fun z hz ↦ ?_) ?_
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hz
    have hmap : GK.map (evalRingHom ((t₁ + q * s : ℤ) : K)) =
        (G.map (evalRingHom ((t₁ + q * s : ℤ) : 𝓞 K))).map (algebraMap (𝓞 K) K) := by
      simp only [GK, map_map]
      congr 1
      refine _root_.Polynomial.ringHom_ext (fun a ↦ by simp) ?_
      simp
    have hQ' : Q'.eval ((t₁ + q * s : ℤ) : K) = algebraMap (𝓞 K) K (μ s) := by
      rw [← hQS s hs]
      simp [Q', eval_comp, hq']
    rw [← coe_evalRingHom, ← eval₂_hom, ← eval_map, hmap, coe_evalRingHom, hQ', eval_map,
      eval₂_hom, hμ s hs, map_zero]
  · rw [Finset.card_image_of_injective _ hinj]
    have hQd : Q'.natDegree ≤ m := by
      refine (natDegree_comp_le).trans ?_
      have h1 : Q.natDegree ≤ m := natDegree_le_of_degree_le hQ.le
      have h2 : (C (q : K)⁻¹ * (X - C (t₁ : K))).natDegree ≤ 1 :=
        natDegree_C_mul_le _ _ |>.trans (natDegree_X_sub_C_le _)
      nlinarith
    have hGK : ∀ i, (GK.coeff i).natDegree ≤ D := fun i ↦ by
      rw [coeff_map]
      exact natDegree_map_le.trans (hD i)
    have := natDegree_eval_le GK Q' hGK hQd
    rw [hm.natDegree_map] at this
    exact this.trans_lt hS

/-- **Hilbert's irreducibility theorem, integral root version.** Let `K` be a number field and
`G ∈ 𝓞 K[t][y]` monic in `y`, separable over `K(t)` and without a root in `K[t]`. Then there is
an integer `n` such that `G(n, y)` has no root in `𝓞 K`. The proof is the `𝔭`-adic form of
Dörge's argument described in the module docstring. -/
theorem _root_.solution {G : (𝓞 K)[X][X]} (hm : G.Monic)
    (hsep : ((G.map (mapRingHom (algebraMap (𝓞 K) K))).map
      (algebraMap K[X] (FractionRing K[X]))).Separable)
    (hroot : ∀ Q : K[X], (G.map (mapRingHom (algebraMap (𝓞 K) K))).eval Q ≠ 0) :
    ∃ n : ℤ, ∀ μ : 𝓞 K, (G.map (evalRingHom (n : 𝓞 K))).eval μ ≠ 0 := by
  classical
  by_cases hd : G.natDegree = 0
  · exact ⟨0, fun μ ↦ by simp [eq_one_of_monic_natDegree_zero hm hd]⟩
  obtain ⟨D, hD⟩ := exists_forall_natDegree_coeff_le G
  set e := Module.finrank ℚ K
  set m := e * D + 1
  set L := G.natDegree * (D + G.natDegree * m) + 1
  set C₃ : ℤ → ℝ := fun t ↦ (m + 1).factorial * ((L : ℝ) ^ m) ^ m *
    ((coeffHouseSum G D + 1) * (|(t : ℝ)| + L + 1) ^ D)
  obtain ⟨t₁, P, hP, hq, hP'⟩ := exists_int_isMaximal hm hd hsep fun t ↦ C₃ t ^ e
  have hC₃ : 0 ≤ C₃ t₁ := by have := coeffHouseSum_nonneg G D; positivity
  set q := Ideal.absNorm P
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (pow_nonneg hC₃ e) hq
  have hq1 : 1 ≤ q := by exact_mod_cast hq0
  by_contra! hcon
  choose μ hμ using hcon
  have hμ' : ∀ s : ℕ, (G.map (evalRingHom ((t₁ : 𝓞 K) + (q : 𝓞 K) * (s : 𝓞 K)))).eval
      (μ (t₁ + q * s)) = 0 := fun s ↦ by
    have := hμ (t₁ + q * s)
    push_cast at this
    exact this
  obtain ⟨r, hr, hS⟩ := exists_lt_card_filter hm (Ideal.absNorm_mem P)
    (fun s ↦ μ (t₁ + q * s)) hμ' (D + G.natDegree * m)
  obtain ⟨c, hc⟩ := POLY.Polynomial.exists_forall_sub_sum_mem_pow G (Ideal.absNorm_mem P) hr
    (hP' r hr) m
  set S := (Finset.range L).filter fun s : ℕ ↦ μ (t₁ + q * s) - r ∈ P
  have hSL : ∀ s ∈ S, s < L := fun s hs ↦ Finset.mem_range.1 (Finset.mem_filter.1 hs).1
  have hmS : m < S.card := by
    have : m ≤ D + G.natDegree * m := le_add_left (Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero hd))
    omega
  have hlt : ((m + 1).factorial * ((L : ℝ) ^ m) ^ m *
      ((coeffHouseSum G D + 1) * (|(t₁ : ℝ)| + L + 1) ^ D * (q : ℝ) ^ D)) ^ e <
      (q : ℝ) ^ m := by
    simpa only [C₃, mul_assoc] using mul_pow_pow_lt hq hq0 (D := D)
  obtain ⟨Q, hQ, hQS⟩ := POLY.exists_degree_lt_forall_eval_eq hSL hmS
    (fun s ↦ μ (t₁ + q * s)) c (fun s hs ↦ hc s _ (Finset.mem_filter.1 hs).2 (hμ' s))
    (fun s hs ↦ house_le_of_lt hm hD t₁ hq1 (hSL s hs) (hμ _)) hlt
  exact hroot _ (eval_comp_eq_zero hm hD t₁ (by omega) hS hQ _ (fun s _ ↦ hμ _) hQS)









end Polynomial

end POLY

end
