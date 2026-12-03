-- Prove2me | solution 1 for KUModComp.psi_subst
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:15:00.555724+00:00
-- url     : https://prove2.me/submissions/1ab43cf9-ee0f-4c1c-8d3c-ff4273cefcb5

import Definitions.hex_cd.hex_13.Def_KUModComp_psi
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false
set_option maxHeartbeats 600000
open MvPolynomial KUModComp
open scoped BigOperators

theorem solution {R : Type*} [CommRing R] {m : ℕ} (h ℓ : ℕ) (hh : 2 ≤ h)
    (f : MvPolynomial (Fin m) R) (hf : ∀ i, f.degreeOf i ≤ h ^ ℓ - 1) :
    aeval (fun p : Fin m × Fin ℓ => (X p.1 : MvPolynomial (Fin m) R) ^ (h ^ (p.2 : ℕ)))
      (psi h ℓ f) = f := by
  classical
  have hdigits (a k : ℕ) :
      (∑ j ∈ Finset.range k, h ^ j * (a / h ^ j % h)) = a % h ^ k := by
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, Nat.mod_one]
    | succ k ih =>
        rw [Finset.sum_range_succ, ih, Nat.mod_pow_succ]
  have hdigitsFin (a : ℕ) :
      (∑ j : Fin ℓ, h ^ (j : ℕ) * (a / h ^ (j : ℕ) % h)) = a % h ^ ℓ := by
    exact (Fin.sum_univ_eq_sum_range
      (fun j : ℕ => h ^ j * (a / h ^ j % h)) ℓ).trans (hdigits a ℓ)
  have hbase (e : Fin m →₀ ℕ) :
      psi h ℓ (monomial e (1 : R)) = monomial (psiExp h ℓ e) (1 : R) := by
    exact (basisMonomials (Fin m) R).constr_basis R
      (fun e => monomial (psiExp h ℓ e) (1 : R)) e
  have hmono (e : Fin m →₀ ℕ) (a : R) :
      psi h ℓ (monomial e a) = monomial (psiExp h ℓ e) a := by
    calc
      psi h ℓ (monomial e a) = psi h ℓ (a • monomial e (1 : R)) := by
        congr 1
        simp [MvPolynomial.smul_monomial]
      _ = a • psi h ℓ (monomial e (1 : R)) := by rw [map_smul]
      _ = monomial (psiExp h ℓ e) a := by
        rw [hbase]
        simp [MvPolynomial.smul_monomial]
  have hback (e : Fin m →₀ ℕ) (a : R) (he : ∀ i, e i < h ^ ℓ) :
      aeval (fun p : Fin m × Fin ℓ =>
        (X p.1 : MvPolynomial (Fin m) R) ^ (h ^ (p.2 : ℕ)))
        (psi h ℓ (monomial e a)) = monomial e a := by
    rw [hmono, MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
    simp only [Finsupp.prod_pow]
    change C a * (∏ p : Fin m × Fin ℓ,
        ((X p.1 : MvPolynomial (Fin m) R) ^ (h ^ (p.2 : ℕ))) ^
          (psiExp h ℓ e) p) = C a * ∏ i : Fin m, X i ^ e i
    congr 1
    rw [Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro i hi
    change (∏ j : Fin ℓ, ((X i : MvPolynomial (Fin m) R) ^ (h ^ (j : ℕ))) ^
        (e i / h ^ (j : ℕ) % h)) = X i ^ e i
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, hdigitsFin, Nat.mod_eq_of_lt (he i)]
  calc
    aeval (fun p : Fin m × Fin ℓ =>
        (X p.1 : MvPolynomial (Fin m) R) ^ (h ^ (p.2 : ℕ))) (psi h ℓ f) =
        ∑ e ∈ f.support, aeval (fun p : Fin m × Fin ℓ =>
          (X p.1 : MvPolynomial (Fin m) R) ^ (h ^ (p.2 : ℕ)))
          (psi h ℓ (monomial e (coeff e f))) := by
      conv_lhs => rw [f.as_sum]
      simp only [map_sum]
    _ = ∑ e ∈ f.support, monomial e (coeff e f) := by
      apply Finset.sum_congr rfl
      intro e he
      apply hback
      intro i
      have hedegree := MvPolynomial.monomial_le_degreeOf i he
      have hbound : e i ≤ h ^ ℓ - 1 := hedegree.trans (hf i)
      have hpow : 0 < h ^ ℓ := pow_pos (by omega : 0 < h) _
      omega
    _ = f := f.as_sum.symm
