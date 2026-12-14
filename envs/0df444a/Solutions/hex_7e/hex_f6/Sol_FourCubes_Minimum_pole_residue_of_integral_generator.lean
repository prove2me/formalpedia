-- Prove2me | solution 1 for FourCubes.Minimum.pole_residue_of_integral_generator
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:01:31.34925+00:00
-- url     : https://prove2.me/submissions/3ff3056d-c603-4401-9311-527f423db0a4

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring
import Theorems.hex_6f.hex_c3.Thm_FourCubes_Minimum_schur_nonunit_quotient

set_option autoImplicit false


section

/-! Arithmetic certificates for the Schur replacement of the prime-selection
step in Section 4. -/
namespace FourCubes.Minimum

/-- The prime divisor of a Schur quotient gives a root of the original
polynomial value and avoids every prime dividing the prescribed modulus. -/
private theorem schur_prime_of_quotient {modulus base value quotient : ℤ}
    (hvalue : value = base * quotient)
    (hcong : quotient ≡ 1 [ZMOD modulus])
    (hlarge : quotient.natAbs ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ value ∧ ¬ (p : ℤ) ∣ modulus := by
  obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hlarge
  have hd : (p : ℤ) ∣ quotient :=
    Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpq)
  refine ⟨p, hp, hvalue ▸ dvd_mul_of_dvd_right hd base, ?_⟩
  intro hm
  have hdiff : (p : ℤ) ∣ 1 - quotient :=
    dvd_trans hm (Int.modEq_iff_dvd.mp hcong)
  have hone : (p : ℤ) ∣ 1 := by
    simpa using Int.dvd_add hdiff hd
  exact hp.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hone))







end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open Polynomial



private theorem schur_prime_at_polynomial_value (f : ℤ[X]) (hf : 0 < f.natDegree)
    (modulus : ℤ) (hm : modulus ≠ 0) :
    ∃ s : ℤ, ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ f.eval s ∧ ¬ (p : ℤ) ∣ modulus := by
  obtain ⟨a, t, q, hq, hc, hn⟩ := schur_nonunit_quotient f hf modulus hm
  exact ⟨a + modulus * f.eval a * t, schur_prime_of_quotient hq hc hn⟩

end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open Polynomial

/-- At an integral algebraic generator, a zero denominator and scaled
inverse witnesses give integral polynomial certificates. Schur then
selects a residue at which the pole excludes an integer inverse. -/
theorem _root_.solution {K : Type*} [Field K] [CharZero K]
    (alpha : K) (ha : IsIntegral ℤ alpha)
    (den num target numInv targetInv : ℤ[X])
    (m n h : ℤ) (hm : m ≠ 0)
    (hn : n ∣ m) (hh : h ∣ m)
    (hd : aeval alpha den = 0)
    (hu : aeval alpha num * aeval alpha numInv = (n : K))
    (hv : aeval alpha target * aeval alpha targetInv = (h : K)) :
    ∃ s : ℤ, ∃ p : ℕ, p.Prime ∧ ¬ (p : ℤ) ∣ m ∧
      (p : ℤ) ∣ den.eval s ∧
      (¬ (p : ℤ) ∣ num.eval s) ∧ (¬ (p : ℤ) ∣ target.eval s) := by
  letI : IsIntegrallyClosed ℤ := GCDMonoid.toIsIntegrallyClosed
  let f := minpoly ℤ alpha
  obtain ⟨d, hd'⟩ := minpoly.isIntegrallyClosed_dvd ha hd
  have hun : aeval alpha (num * numInv - C n) = 0 := by
    simp [hu]
  have hvt : aeval alpha (target * targetInv - C h) = 0 := by
    simp [hv]
  obtain ⟨u, hu'⟩ := minpoly.isIntegrallyClosed_dvd ha hun
  obtain ⟨v, hv'⟩ := minpoly.isIntegrallyClosed_dvd ha hvt
  obtain ⟨s, p, hp, hroot, hfresh⟩ :=
    schur_prime_at_polynomial_value f (minpoly.natDegree_pos ha) m hm
  have hde : den.eval s = f.eval s * d.eval s := by
    simpa [f] using congrArg (eval s) hd'
  have hue : num.eval s * numInv.eval s - n = f.eval s * u.eval s := by
    simpa [f] using congrArg (eval s) hu'
  have hve : target.eval s * targetInv.eval s - h = f.eval s * v.eval s := by
    simpa [f] using congrArg (eval s) hv'
  refine ⟨s, p, hp, hfresh, hde ▸ dvd_mul_of_dvd_left hroot _, ?_, ?_⟩
  · intro hnum
    apply hfresh (dvd_trans ?_ hn)
    have he : n = num.eval s * numInv.eval s - f.eval s * u.eval s := by omega
    rw [he]
    exact Int.dvd_sub (dvd_mul_of_dvd_left hnum _) (dvd_mul_of_dvd_left hroot _)
  · intro htarget
    apply hfresh (dvd_trans ?_ hh)
    have he : h = target.eval s * targetInv.eval s - f.eval s * v.eval s := by omega
    rw [he]
    exact Int.dvd_sub (dvd_mul_of_dvd_left htarget _) (dvd_mul_of_dvd_left hroot _)



end FourCubes.Minimum

end
