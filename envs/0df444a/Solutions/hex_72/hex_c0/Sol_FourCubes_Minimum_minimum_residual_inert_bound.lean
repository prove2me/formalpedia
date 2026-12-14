-- Prove2me | solution 1 for FourCubes.Minimum.minimum_residual_inert_bound
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:04:16.825188+00:00
-- url     : https://prove2.me/submissions/13c34212-50ba-4934-9401-365095160085

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_39.hex_41.Def_FourCubesMinimum_FourCubes_MinimumPairSumContent
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_dd.hex_a4.Def_FourCubesMinimum_FourCubes_MinimumPolynomialNorm
import Definitions.hex_30.hex_c7.Def_FourCubesMinimum_FourCubes_MinimumContent
import Theorems.hex_9f.hex_28.Thm_FourCubes_Minimum_inert_eisenstein_norm_residue_zero
import Theorems.hex_dc.hex_da.Thm_FourCubes_Minimum_minimum_rational_pair_norms
import Theorems.hex_27.hex_9e.Thm_FourCubes_Minimum_mvPolynomial_clear_denominator

set_option autoImplicit false


section

/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]





































end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}













private theorem cubeSum_map [CommRing R] [CommRing S] (f : R →+* S) (q : Quadruple R) :
    (q.map f).cubeSum = f q.cubeSum := by
  simp [map, cubeSum]

end Quadruple



section Formula

variable {R : Type*} [CommRing R]






























































end Formula








































end FourCubes

end

section

namespace FourCubes.Minimum





/-- If an inert prime divides an integral Eisenstein norm, its square
also divides the norm. -/
private theorem inert_eisenstein_norm_sq_dvd {p : ℕ} (prime : p.Prime) (hp : p % 3 = 2)
    (a b : ℤ) (h : (p : ℤ) ∣ a^2-a*b+b^2) :
    (p : ℤ)^2 ∣ a^2-a*b+b^2 := by
  letI : Fact p.Prime := ⟨prime⟩
  have hz : (a : ZMod p)^2-(a : ZMod p)*(b : ZMod p)+(b : ZMod p)^2 = 0 := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  obtain ⟨ha,hb⟩ := inert_eisenstein_norm_residue_zero p hp _ _ hz
  obtain ⟨u,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
  obtain ⟨v,rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  exact ⟨u^2-u*v+v^2, by ring⟩

/-- Clearing denominators that are units at p preserves the exclusion of
valuation one, even after multiplying by a rational normalization. -/
private theorem inert_cleared_norm_sq_dvd {p : ℕ} (prime : p.Prime) (hp : p % 3 = 2)
    (a b c d z : ℤ) (hc : ¬ (p : ℤ) ∣ c) (hd : ¬ (p : ℤ) ∣ d)
    (h : d*z = c*(a^2-a*b+b^2)) (hz : (p : ℤ) ∣ z) :
    (p : ℤ)^2 ∣ z := by
  have hP := Nat.prime_iff_prime_int.mp prime
  have hn : (p : ℤ) ∣ a^2-a*b+b^2 :=
    (hP.dvd_mul.mp (h ▸ dvd_mul_of_dvd_right hz d)).resolve_left hc
  have hs := inert_eisenstein_norm_sq_dvd prime hp a b hn
  have hrel : IsRelPrime ((p : ℤ)^2) d := (hP.irreducible.isRelPrime_iff_not_dvd.mpr hd).pow_left
  exact hrel.dvd_of_dvd_mul_left (h.symm ▸ dvd_mul_of_dvd_right hs c)

/-- At a hit with unit content the pair sum has a single factor p, so its
entire p-divisibility must come from its gcd factor. -/
private theorem pair_factor_dvd_of_norm {p : ℕ} (prime : p.Prime)
    (g z c x : ℤ) (hc : ¬ (p : ℤ) ∣ c) (hx : ¬ (p : ℤ) ∣ x)
    (h : g*z = c*((p : ℤ)*x))
    (hnorm : (p : ℤ) ∣ z → (p : ℤ)^2 ∣ z) : (p : ℤ) ∣ g := by
  by_contra hg
  have hP := Nat.prime_iff_prime_int.mp prime
  have hcx : ¬ (p : ℤ) ∣ c*x := fun hd => (hP.dvd_mul.mp hd).elim hc hx
  have hz : (p : ℤ) ∣ z := (hP.dvd_mul.mp
    (h.symm ▸ dvd_mul_of_dvd_right (dvd_mul_right (p : ℤ) x) c)).resolve_left hg
  have hsq : (p : ℤ)^2 ∣ c*((p : ℤ)*x) := h ▸ dvd_mul_of_dvd_right (hnorm hz) g
  rw [pow_two, mul_left_comm c, mul_dvd_mul_iff_left hP.ne_zero] at hsq
  exact hcx hsq

/-- The cleared gcd-product identity and the three norm restrictions
contradict a hit with unit content. -/
private theorem inert_unit_content_contradiction {p : ℕ} (prime : p.Prime)
    (g z c x : Fin 3 → ℤ) (d e s : ℤ)
    (hc : ∀ j, ¬ (p : ℤ) ∣ c j) (hx : ∀ j, ¬ (p : ℤ) ∣ x j)
    (he : ¬ (p : ℤ) ∣ e) (hs : ¬ (p : ℤ) ∣ s)
    (hpair : ∀ j, g j*z j = c j*((p : ℤ)*x j))
    (hnorm : ∀ j, (p : ℤ) ∣ z j → (p : ℤ)^2 ∣ z j)
    (hprod : d*(∏ j, g j) = e*((p : ℤ)*s)) : False := by
  have hP := Nat.prime_iff_prime_int.mp prime
  have hg : ∀ j, (p : ℤ) ∣ g j := fun j =>
    pair_factor_dvd_of_norm prime (g j) (z j) (c j) (x j) (hc j) (hx j) (hpair j) (hnorm j)
  have hdiv : (p : ℤ)^3 ∣ ∏ j, g j := by
    simpa using Finset.prod_dvd_prod_of_dvd (s := Finset.univ) (fun _ => (p : ℤ)) g (fun j _ => hg j)
  have hsq : (p : ℤ)^2 ∣ e*((p : ℤ)*s) :=
    hprod ▸ dvd_mul_of_dvd_right ((pow_dvd_pow _ (by decide : 2 ≤ 3)).trans hdiv) d
  rw [pow_two, mul_left_comm e, mul_dvd_mul_iff_left hP.ne_zero] at hsq
  exact (hP.dvd_mul.mp hsq).elim he hs





end FourCubes.Minimum

end

section


namespace FourCubes.Minimum

open MvPolynomial

















private theorem rational_den_mul (q : ℚ) : (q.den : ℚ)*q = q.num := by
  rw [mul_comm]
  apply (eq_div_iff (by exact_mod_cast q.den_nz)).mp
  exact q.num_div_den.symm

private theorem minimum_integer_inert_certificate {σ : Type*} (v : Quadruple (MvPolynomial σ ℤ))
    (hcube : v.cubeSum = 0)
    (hprim : ∀ p : MvPolynomial σ ℚ,
      p ∣ map (algebraMap ℤ ℚ) v.x → p ∣ map (algebraMap ℤ ℚ) v.y →
      p ∣ map (algebraMap ℤ ℚ) v.z → p ∣ map (algebraMap ℤ ℚ) v.w → IsUnit p)
    (hs : minimumTotalSum v ≠ 0)
    (hL : ∀ j, minimumLeftPairSum v j ≠ 0) (hR : ∀ j, minimumRightPairSum v j ≠ 0) :
    Nonempty (MinimumInertCertificate v) := by
  let f := map (σ := σ) (algebraMap ℤ ℚ)
  let V := v.map f
  have fi : Function.Injective f := MvPolynomial.map_injective _ (Int.cast_injective (α := ℚ))
  have hV : V.cubeSum = 0 := by rw [show V = _ from rfl,Quadruple.cubeSum_map,hcube,map_zero]
  have hVs : minimumTotalSum V = f (minimumTotalSum v) := by
    simp [V,minimumTotalSum,Quadruple.map]
  have hVL (j : Fin 3) : minimumLeftPairSum V j = f (minimumLeftPairSum v j) := by
    fin_cases j <;> simp [V,minimumLeftPairSum,Quadruple.map]
  have hVR (j : Fin 3) : minimumRightPairSum V j = f (minimumRightPairSum v j) := by
    fin_cases j <;> simp [V,minimumRightPairSum,Quadruple.map]
  obtain ⟨G,U,A,B,k,c,hk,hc,hp,hn,hprod⟩ := minimum_rational_pair_norms V hV hprim
    (by rw [hVs]; exact (map_ne_zero_iff f fi).mpr hs)
    (fun j => by rw [hVL]; exact (map_ne_zero_iff f fi).mpr (hL j))
    (fun j => by rw [hVR]; exact (map_ne_zero_iff f fi).mpr (hR j))
  choose dg hdg g hfg using fun j => mvPolynomial_clear_denominator (R := ℤ) (G j)
  choose du hdu u hfu using fun j => mvPolynomial_clear_denominator (R := ℤ) (U j)
  choose da hda a hfa using fun j => mvPolynomial_clear_denominator (R := ℤ) (A j)
  choose db hdb b hfb using fun j => mvPolynomial_clear_denominator (R := ℤ) (B j)
  let d (j : Fin 3) := da j * db j
  refine ⟨{
    g := g
    u := u
    a := fun j => C (db j)*a j
    b := fun j => C (da j)*b j
    pairScale := fun j => dg j*du j
    normDen := fun j => ((k j).den : ℤ)*(d j)^2
    normNum := fun j => du j*(k j).num
    prodDen := c.den
    prodNum := (∏ j, dg j)*c.num
    pairScale_ne := fun j => mul_ne_zero (hdg j) (hdu j)
    normDen_ne := fun j => mul_ne_zero (Int.natCast_ne_zero.mpr (k j).den_nz)
      (pow_ne_zero _ (mul_ne_zero (hda j) (hdb j)))
    normNum_ne := fun j => mul_ne_zero (hdu j) (Rat.num_ne_zero.mpr (hk j))
    prodNum_ne := mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => hdg j) (Rat.num_ne_zero.mpr hc)
    pair_eq := ?_
    norm_eq := ?_
    prod_eq := ?_ }⟩
  · intro j
    apply fi
    simp only [f,map_mul,map_C]
    rw [show map (algebraMap ℤ ℚ) (g j) = _ from hfg j,show map (algebraMap ℤ ℚ) (u j) = _ from hfu j,
      ← show minimumLeftPairSum V j = f (minimumLeftPairSum v j) from hVL j,hp j]
    ring
  · intro j
    apply fi
    simp only [f,map_mul,map_C,map_add,map_sub,map_pow]
    rw [show map (algebraMap ℤ ℚ) (u j) = _ from hfu j,show map (algebraMap ℤ ℚ) (a j) = _ from hfa j,
      show map (algebraMap ℤ ℚ) (b j) = _ from hfb j,hn j]
    simp only [d,map_mul]
    have hC : C ((algebraMap ℤ ℚ) ((k j).den : ℤ))*C (k j) =
        (C ((algebraMap ℤ ℚ) (k j).num) : MvPolynomial σ ℚ) := by
      rw [← C_mul]
      exact congrArg C (rational_den_mul (k j))
    linear_combination (C (du j : ℚ))*(C (da j : ℚ)*C (db j : ℚ))^2 *
      ((A j)^2-A j*B j+(B j)^2)*hC
  · apply fi
    have hG : ∏ j, f (g j) = C ((∏ j, dg j : ℤ) : ℚ)*(∏ j, G j) := by
      calc
        _ = ∏ j, C ((algebraMap ℤ ℚ) (dg j))*G j := Finset.prod_congr rfl (fun j _ => hfg j)
        _ = _ := by rw [Finset.prod_mul_distrib, ← map_prod, ← map_prod]; rfl
    rw [map_mul,map_mul,map_prod,map_C,map_C,hG,← hVs,hprod]
    simp only [map_mul]
    have hC : C ((algebraMap ℤ ℚ) (c.den : ℤ))*C c =
        (C ((algebraMap ℤ ℚ) c.num) : MvPolynomial σ ℚ) := by
      rw [← C_mul]
      exact congrArg C (rational_den_mul c)
    linear_combination C ((∏ j, dg j : ℤ) : ℚ) * minimumTotalSum V * hC

private theorem minimumLeftPairSum_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Quadruple R) (j : Fin 3) :
    minimumLeftPairSum (v.map f) j = f (minimumLeftPairSum v j) := by
  fin_cases j <;> simp [minimumLeftPairSum,Quadruple.map]

private theorem minimumRightPairSum_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Quadruple R) (j : Fin 3) :
    minimumRightPairSum (v.map f) j = f (minimumRightPairSum v j) := by
  fin_cases j <;> simp [minimumRightPairSum,Quadruple.map]

private theorem minimumTotalSum_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (v : Quadruple R) : minimumTotalSum (v.map f) = f (minimumTotalSum v) := by
  simp [minimumTotalSum,Quadruple.map]

private theorem minimumLeftPairSum_scale {R : Type*} [CommRing R]
    (v : Quadruple R) (d : R) (j : Fin 3) :
    minimumLeftPairSum (v.scale d) j = d*minimumLeftPairSum v j := by
  fin_cases j <;> simp [minimumLeftPairSum,Quadruple.scale,mul_add]

private theorem minimumRightPairSum_scale {R : Type*} [CommRing R]
    (v : Quadruple R) (d : R) (j : Fin 3) :
    minimumRightPairSum (v.scale d) j = d*minimumRightPairSum v j := by
  fin_cases j <;> simp [minimumRightPairSum,Quadruple.scale,mul_add]

private theorem minimumTotalSum_scale {R : Type*} [CommRing R]
    (v : Quadruple R) (d : R) : minimumTotalSum (v.scale d) = d*minimumTotalSum v := by
  simp [minimumTotalSum,Quadruple.scale,mul_add]

private theorem minimum_large_prime_not_dvd {p : ℕ} {a : ℤ} (h : a.natAbs < p) (ha : a ≠ 0) :
    ¬ (p : ℤ) ∣ a := fun hd => h.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero hd ha)

/-- Outside a bound determined by the residual polynomial tuple, inert
primes cannot be carried by a hit of that tuple at which the selected sums
of the rescaled target are prime to p. -/
theorem _root_.solution {σ : Type*} (v : Quadruple (MvPolynomial σ ℤ))
    (hcube : v.cubeSum = 0)
    (hprim : ∀ p : MvPolynomial σ ℚ,
      p ∣ map (algebraMap ℤ ℚ) v.x → p ∣ map (algebraMap ℤ ℚ) v.y →
      p ∣ map (algebraMap ℤ ℚ) v.z → p ∣ map (algebraMap ℤ ℚ) v.w → IsUnit p) :
    ∃ bound : ℕ, ∀ p : ℕ, p.Prime → p % 3 = 2 → bound < p →
      ∀ (t : σ → ℤ) (q : Quadruple ℤ),
        (∀ j, ¬ (p : ℤ) ∣ minimumLeftPairSum q j) →
        (∀ j, minimumRightPairSum q j ≠ 0) →
        ¬ (p : ℤ) ∣ minimumTotalSum q → v.map (eval t) ≠ q.scale (p : ℤ) := by
  classical
  by_cases hgood : minimumTotalSum v ≠ 0 ∧
    (∀ j, minimumLeftPairSum v j ≠ 0) ∧ (∀ j, minimumRightPairSum v j ≠ 0)
  · obtain ⟨E⟩ := minimum_integer_inert_certificate v hcube hprim hgood.1 hgood.2.1 hgood.2.2
    let bnd (j : Fin 3) := max (E.pairScale j).natAbs (max (E.normDen j).natAbs (E.normNum j).natAbs)
    let bound := max E.prodNum.natAbs (Finset.univ.sup bnd)
    refine ⟨bound,fun p hp hm hbound t q hqL hqR hqS hhit => ?_⟩
    have hb (j : Fin 3) : bnd j < p :=
      ((Finset.le_sup (s := Finset.univ) (f := bnd) (Finset.mem_univ j)).trans (le_max_right _ _)).trans_lt hbound
    have hpC (j : Fin 3) : ¬ (p : ℤ) ∣ E.pairScale j :=
      minimum_large_prime_not_dvd ((le_max_left _ _).trans_lt (hb j)) (E.pairScale_ne j)
    have hpD (j : Fin 3) : ¬ (p : ℤ) ∣ E.normDen j :=
      minimum_large_prime_not_dvd (((le_max_left _ _).trans (le_max_right _ _)).trans_lt (hb j)) (E.normDen_ne j)
    have hpN (j : Fin 3) : ¬ (p : ℤ) ∣ E.normNum j :=
      minimum_large_prime_not_dvd (((le_max_right _ _).trans (le_max_right _ _)).trans_lt (hb j)) (E.normNum_ne j)
    have hn : ¬ (p : ℤ) ∣ E.prodNum :=
      minimum_large_prime_not_dvd ((le_max_left _ _).trans_lt hbound) E.prodNum_ne
    refine inert_unit_content_contradiction hp (fun j => (E.g j).eval t)
      (fun j => (E.u j).eval t) E.pairScale (minimumLeftPairSum q)
      E.prodDen E.prodNum (minimumTotalSum q) hpC hqL hn hqS ?_ ?_ ?_
    · intro j
      have h := congrArg (eval t) (E.pair_eq j)
      simpa only [map_mul,eval_C,← minimumLeftPairSum_map,hhit,minimumLeftPairSum_scale] using h
    · intro j
      apply inert_cleared_norm_sq_dvd hp hm ((E.a j).eval t) ((E.b j).eval t) _ _ _ (hpN j) (hpD j)
      simpa only [map_mul,eval_C,map_add,map_sub,map_pow] using congrArg (eval t) (E.norm_eq j)
    · simpa only [map_mul,map_prod,eval_C,← minimumTotalSum_map,hhit,minimumTotalSum_scale] using
        congrArg (eval t) E.prod_eq
  · refine ⟨0,fun p hp _ _ t q hqL hqR hqS hhit => hgood ⟨?_,?_,?_⟩⟩
    · intro h
      have H := congrArg (eval t) h
      rw [← minimumTotalSum_map,hhit,minimumTotalSum_scale,map_zero] at H
      exact hqS ((mul_eq_zero.mp H).resolve_left (Int.natCast_ne_zero.mpr hp.ne_zero) ▸ dvd_zero _)
    · intro j h
      have H := congrArg (eval t) h
      rw [← minimumLeftPairSum_map,hhit,minimumLeftPairSum_scale,map_zero] at H
      exact hqL j ((mul_eq_zero.mp H).resolve_left (Int.natCast_ne_zero.mpr hp.ne_zero) ▸ dvd_zero _)
    · intro j h
      have H := congrArg (eval t) h
      rw [← minimumRightPairSum_map,hhit,minimumRightPairSum_scale,map_zero] at H
      exact hqR j ((mul_eq_zero.mp H).resolve_left (Int.natCast_ne_zero.mpr hp.ne_zero))



end FourCubes.Minimum

end
