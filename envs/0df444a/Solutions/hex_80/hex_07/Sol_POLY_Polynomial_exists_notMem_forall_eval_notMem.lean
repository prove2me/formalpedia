-- Prove2me | solution 1 for POLY.Polynomial.exists_notMem_forall_eval_notMem
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:21:00.744785+00:00
-- url     : https://prove2.me/submissions/bbe28a54-7349-49ad-92be-c25f3952d3fb

import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Topology.Algebra.Order.Field
import Definitions.hex_54.hex_16.Def_FourCubesMinimum_ChebotarevBridge
import Theorems.hex_f4.hex_89.Thm_NumberField_Chebotarev_hia_exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk
import Theorems.hex_e6.hex_83.Thm_NumberField_Chebotarev_hia_infinite_frobeniusPrimeSet
import Theorems.hex_c7.hex_7b.Thm_POLY_exists_forall_smul_ne

set_option autoImplicit false


section
/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file third-party/TauCeti-LICENSE.
Authors: Bastiaan J Braams
Adapted for the Prove2Me environment on Lean 4.33.1.
-/


/-!
# Irreducible polynomials without roots modulo infinitely many primes

Let `K` be a number field and let `f ∈ 𝓞_K[x]` be monic, irreducible over `K` and of degree
greater than one. Then `f` has no root modulo infinitely many primes `𝔭` of `𝓞_K`: no `w ∈ 𝓞_K`
has `f(w) ∈ 𝔭`. By Jordan's lemma the Galois group of the splitting field `L` of `f`, acting
transitively on the roots, contains an element `σ` fixing no root; by the Chebotarev density
theorem `σ` is a Frobenius element at a prime `𝔔` of `𝓞_L` above infinitely many primes `𝔭`. If
`f(w) ∈ 𝔭`, then `w ≡ α (mod 𝔔)` for a root `α`, hence `w ≡ σ α (mod 𝔔)`, and `α - σ α ∈ 𝔔`;
this happens only for the finitely many `𝔭` dividing the norm of the product of the differences
of distinct roots.

## Main results

* `POLY.exists_forall_smul_ne`: **Jordan's lemma**, a finite group acting transitively on a
  finite set with more than one element contains an element without fixed points.
* `POLY.Polynomial.irreducible_scaleRoots`: scaling the roots of an irreducible polynomial over
  a field by a nonzero element preserves irreducibility.
* `POLY.Polynomial.exists_notMem_forall_eval_notMem`: an irreducible monic polynomial over
  `𝓞_K` of degree greater than one has no root modulo some prime not containing a given nonzero
  element.

The Chebotarev density theorem is TauCeti's `NumberField.Chebotarev.hia_infinite_frobeniusPrimeSet`.

## References

* A. Schinzel, *Polynomials with special regard to reducibility*, Cambridge University Press
  (2000), Section 4.4 (Hilbert's irreducibility theorem over number fields, with arithmetic
  progressions), where the corresponding step uses reduction modulo primes of degree one.
* J.-P. Serre, *On a theorem of Jordan*, Bull. Amer. Math. Soc. 40 (2003), 429–440, Theorem 1.
-/

open Polynomial IsDedekindDomain
open scoped NumberField

namespace POLY





namespace Polynomial



/-- The Galois group of an irreducible polynomial acts transitively on its roots in the
splitting field, for the action by restriction. -/
private theorem isPretransitive_galActionAux {F : Type*} [Field F] {g : F[X]} (hg : Irreducible g) :
    @MulAction.IsPretransitive g.Gal (g.rootSet g.SplittingField)
      (Polynomial.Gal.galActionAux g).toSMul := by
  refine ⟨fun x y ↦ ?_⟩
  have hx := minpoly.eq_of_irreducible hg (mem_rootSet.mp x.2).2
  have hy := minpoly.eq_of_irreducible hg (mem_rootSet.mp y.2).2
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit g.SplittingField).mp (hy.symm.trans hx)
  exact ⟨σ, Subtype.ext hσ⟩

variable {K : Type*} [Field K] [NumberField K]

/-- **An irreducible polynomial has no root modulo infinitely many primes.** Let `f ∈ 𝓞_K[x]`
be monic, irreducible over `K` and of degree greater than one, and let `c ∈ 𝓞_K` be nonzero.
There is a prime `𝔭` of `𝓞_K` with `c ∉ 𝔭` such that no `w ∈ 𝓞_K` has `f(w) ∈ 𝔭`. -/
theorem _root_.solution [NumberField.Chebotarev.DensityInputs K] {f : (𝓞 K)[X]} (hf : f.Monic)
    (hirr : Irreducible (f.map (algebraMap (𝓞 K) K))) (hdeg : 1 < f.natDegree) {c : 𝓞 K}
    (hc : c ≠ 0) :
    ∃ 𝔭 : HeightOneSpectrum (𝓞 K), c ∉ 𝔭.asIdeal ∧ ∀ w : 𝓞 K, f.eval w ∉ 𝔭.asIdeal := by
  classical
  set g := f.map (algebraMap (𝓞 K) K) with hg
  set L := g.SplittingField
  have : NumberField L := NumberField.of_module_finite K L
  have hsep : g.Separable := hirr.separable
  have : IsGalois K L := IsGalois.of_separable_splitting_field hsep
  let : MulAction g.Gal (g.rootSet L) := Polynomial.Gal.galActionAux g
  have := isPretransitive_galActionAux hirr
  obtain ⟨σ, hσ⟩ := exists_forall_smul_ne (G := g.Gal) (X := g.rootSet L) (by
    rw [Nat.card_eq_fintype_card, card_rootSet_eq_natDegree hsep (SplittingField.splits g), hg,
      hf.natDegree_map]
    exact hdeg)
  -- the roots of `f` are integral
  have hint (x : g.rootSet L) : IsIntegral ℤ (x : L) := by
    have hx : aeval (x : L) f = 0 := by
      rw [← aeval_map_algebraMap K, ← hg]
      exact (mem_rootSet.mp x.2).2
    exact isIntegral_trans (R := ℤ) (A := 𝓞 K) _ ⟨f, hf, by rwa [← aeval_def]⟩
  let ι : g.rootSet L → 𝓞 L := fun x ↦ ⟨x, hint x⟩
  have hprod : f.map (algebraMap (𝓞 K) (𝓞 L)) = ∏ x : g.rootSet L, (X - C (ι x)) := by
    apply Polynomial.map_injective (algebraMap (𝓞 L) L)
      _root_.NumberField.RingOfIntegers.coe_injective
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, Polynomial.map_prod,
      IsScalarTower.algebraMap_eq (𝓞 K) K L, ← Polynomial.map_map, ← hg]
    have hm : (g.map (algebraMap K L)).Monic := hf.map _ |>.map _
    have hcard := (SplittingField.splits g).natDegree_eq_card_roots
    rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hcard.symm]
    have hX (i : g.rootSet L) : (X - C (ι i)).map (algebraMap (𝓞 L) L) = X - C (i : L) := by
      rw [Polynomial.map_sub, map_X, map_C]
      rfl
    simp_rw [hX]
    rw [← Finset.prod_subtype ((g.aroots L).toFinset) (fun x ↦ by simp [mem_rootSet])
        (fun a : L ↦ X - C a), Finset.prod_eq_multiset_prod,
      Multiset.toFinset_val, Multiset.dedup_eq_self.2 (nodup_roots hsep.map)]
  -- the product of the differences of distinct roots, and its norm
  set D : 𝓞 L := ∏ xy ∈ (Finset.univ : Finset (g.rootSet L × g.rootSet L)).filter
    (fun xy ↦ xy.1 ≠ xy.2), (ι xy.1 - ι xy.2)
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun xy hxy ↦ sub_ne_zero.2 fun h ↦
    (Finset.mem_filter.1 hxy).2 (Subtype.ext (congrArg (fun y : 𝓞 L ↦ (y : L)) h))
  set e := Algebra.intNorm (𝓞 K) (𝓞 L) D
  have he : e ≠ 0 := by simpa [e] using hD
  have hfin (a : 𝓞 K) (ha : a ≠ 0) : {𝔭 : HeightOneSpectrum (𝓞 K) | a ∈ 𝔭.asIdeal}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {a}) (by simpa using ha)).subset fun 𝔭 h ↦
      Ideal.dvd_iff_le.2 ((Ideal.span_singleton_le_iff_mem _).2 h)
  obtain ⟨𝔭, h𝔭S, h𝔭E⟩ := ((_root_.NumberField.Chebotarev.hia_infinite_frobeniusPrimeSet K L
    (ConjClasses.mk σ)).sdiff ((hfin c hc).union (hfin e he))).nonempty
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at h𝔭E
  refine ⟨𝔭, h𝔭E.1, fun w hw ↦ h𝔭E.2 ?_⟩
  obtain ⟨⟨Q, hQ, hQ𝔭⟩, hFrob⟩ :=
    _root_.NumberField.Chebotarev.hia_exists_isArithFrobAt_of_mem_frobeniusPrimeSet_mk h𝔭S
  have hover : 𝔭.asIdeal = Q.comap (algebraMap (𝓞 K) (𝓞 L)) := hQ𝔭.over
  have hwQ : algebraMap (𝓞 K) (𝓞 L) (f.eval w) ∈ Q := by
    rw [hover] at hw
    exact hw
  rw [← eval₂_at_apply, ← eval_map, hprod, eval_prod] at hwQ
  obtain ⟨x, -, hx⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hQ)).1 hwQ
  have hσQ : algebraMap (𝓞 K) (𝓞 L) w - ι (σ • x) ∈ Q := by
    have h := hFrob (algebraMap (𝓞 K) (𝓞 L) w - ι x)
    rw [Q.sub_mem_iff_left (Ideal.pow_mem_of_mem Q (by simpa using hx) _ hFrob.card_pos),
      map_sub, AlgHom.commutes] at h
    exact h
  have hdiff : ι x - ι (σ • x) ∈ Q := by
    have := Q.sub_mem hσQ (by simpa using hx)
    rwa [sub_sub_sub_cancel_left] at this
  have hDQ : D ∈ Q := Ideal.mem_of_dvd _ (Finset.dvd_prod_of_mem _ (Finset.mem_filter.2
    ⟨Finset.mem_univ (x, σ • x), (hσ x).symm⟩)) hdiff
  rw [hover]
  exact Ideal.mem_comap.2 (Ideal.mem_of_dvd _ (Algebra.dvd_algebraMap_intNorm_self _ _ D) hDQ)

end Polynomial

end POLY

end
