-- Prove2me | solution 1 for POLY.Polynomial.exists_irreducible_map_evalRingHom
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:43:13.007037+00:00
-- url     : https://prove2.me/submissions/e0f6515a-f707-4532-9de9-51481d6e4bb6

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
import Theorems.hex_48.hex_00.Thm_POLY_Polynomial_exists_forall_eval_ne_zero
import Theorems.hex_fa.hex_c8.Thm_POLY_Polynomial_exists_map_eq_scaleRoots
import Theorems.hex_66.hex_63.Thm_POLY_Polynomial_exists_monic_separable_resolvent

set_option autoImplicit false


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







end Polynomial

section NumberField

variable {K : Type*} [Field K] [NumberField K]

























end NumberField


namespace Polynomial

open NumberField

variable {K : Type*} [Field K] [NumberField K]



















/-- In characteristic zero, the derivative commutes with `scaleRoots`. -/
private theorem derivative_scaleRoots {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (p : R[X])
    (r : R) : derivative (p.scaleRoots r) = (derivative p).scaleRoots r := by
  ext n
  rw [coeff_derivative, coeff_scaleRoots, coeff_scaleRoots, coeff_derivative,
    natDegree_derivative, Nat.sub_sub, add_comm 1 n]
  ring

/-- Over a domain of characteristic zero, `scaleRoots` by a unit preserves separability. -/
private theorem separable_scaleRoots {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {p : R[X]}
    (hp : p.Separable) {r : R} (hr : IsUnit r) : (p.scaleRoots r).Separable := by
  rw [Separable, derivative_scaleRoots]
  exact isCoprime_scaleRoots _ _ r hr hp



/-- **Hilbert's irreducibility theorem, one specialization**: over a number field `K`, a monic
irreducible `F ∈ K[t][x]` has an irreducible specialization `F(t₀, x) ∈ K[x]` at some integer
`t₀`. Hilbert (1892); Prasolov, Theorem 2.4.1, p. 65 (over `ℚ`), with Dörge's proof on
pp. 65–68. The proof combines the resolvent reduction
(`POLY.Polynomial.exists_monic_separable_resolvent`) with the `𝔭`-adic form of Dörge's argument
(`POLY.Polynomial.exists_forall_eval_ne_zero`). -/
theorem _root_.solution {F : K[X][X]} (hm : F.Monic) (hF : Irreducible F) :
    ∃ t₀ : ℤ, Irreducible (F.map (evalRingHom (t₀ : K))) := by
  have hirr : Irreducible (F.map (algebraMap K[X] (FractionRing K[X]))) :=
    hm.irreducible_iff_irreducible_map_fraction_map.1 hF
  obtain ⟨R, hRm, hRsep, hRroot, hRirr⟩ :=
    POLY.Polynomial.exists_monic_separable_resolvent hm hirr
  obtain ⟨a, ha0, G, hGm, hG⟩ := exists_map_eq_scaleRoots hRm
  set a' := algebraMap (𝓞 K) K a
  have ha' : a' ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).2 ha0
  have hsep : ((G.map (mapRingHom (algebraMap (𝓞 K) K))).map
      (algebraMap K[X] (FractionRing K[X]))).Separable := by
    rw [hG, map_scaleRoots _ _ _ (by rw [hRm.leadingCoeff, map_one]; exact one_ne_zero)]
    refine separable_scaleRoots hRsep (IsUnit.mk0 _ ?_)
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _), C_eq_zero]
    exact ha'
  have hroot : ∀ Q : K[X], (G.map (mapRingHom (algebraMap (𝓞 K) K))).eval Q ≠ 0 := by
    intro Q hQ
    have h1 : R.eval (C a'⁻¹ * Q) = 0 := by
      have := scaleRoots_eval_mul R (C a'⁻¹ * Q) (C a')
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha', C_1, one_mul, ← hG, hQ] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (C_ne_zero.2 ha'))
    exact hRroot (algebraMap _ _ (C a'⁻¹ * Q)) (by rw [IsRoot, eval_map, eval₂_hom, h1, map_zero])
  obtain ⟨n, hn⟩ := exists_forall_eval_ne_zero hGm hsep hroot
  refine ⟨n, hRirr K (evalRingHom (n : K)) fun z hz ↦ ?_⟩
  have hmap : (G.map (evalRingHom (n : 𝓞 K))).map (algebraMap (𝓞 K) K) =
      (R.map (evalRingHom (n : K))).scaleRoots a' := by
    have ha'' : a' = evalRingHom (n : K) (C a') := by simp
    rw [ha'', ← map_scaleRoots _ _ _ (by rw [hRm.leadingCoeff, map_one]; exact one_ne_zero), ← hG,
      map_map, map_map]
    congr 1
    refine _root_.Polynomial.ringHom_ext (fun x ↦ by simp) ?_
    simp
  have hw : ((G.map (evalRingHom (n : 𝓞 K))).map (algebraMap (𝓞 K) K)).eval (a' * z) = 0 := by
    rw [hmap, scaleRoots_eval_mul, hz.eq_zero, mul_zero]
  have hint : IsIntegral (𝓞 K) (a' * z) :=
    ⟨G.map (evalRingHom (n : 𝓞 K)), hGm.map _, by rwa [eval_map] at hw⟩
  obtain ⟨w, hw'⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine hn w ((map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).1 ?_)
  rw [← eval₂_hom, ← eval_map, hw', hw]

end Polynomial

end POLY

end
