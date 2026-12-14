-- Prove2me | solution 1 for FourCubes.Minimum.exists_inert_prime_gt
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:32:32.378738+00:00
-- url     : https://prove2.me/submissions/becc0502-785e-4090-8dd3-a27fc77892cc

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic

set_option autoImplicit false


section

namespace FourCubes.Minimum













/-- The elementary prime-existence argument for the class 2 modulo 3,
with an arbitrary size bound. -/
theorem _root_.solution (bound : ℕ) :
    ∃ p : ℕ, p.Prime ∧ p % 3 = 2 ∧ bound < p := by
  let M := (bound+1).factorial
  let N := 3*M-1
  have hM : 0 < M := Nat.factorial_pos _
  have hN : N ≠ 0 := by dsimp [N]; omega
  have hmod : N % 3 = 2 := by dsimp [N]; omega
  have hfactor : ∃ p ∈ N.primeFactorsList, p % 3 = 2 := by
    by_contra hn
    have hone (p) (hp : p ∈ N.primeFactorsList) : p % 3 = 1 := by
      have hdiv := Nat.dvd_of_mem_primeFactorsList hp
      have h3 : p % 3 ≠ 0 := by
        intro h
        have H := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans hdiv)
        omega
      have h2 : p % 3 ≠ 2 := fun h => hn ⟨p,hp,h⟩
      omega
    have prod_one (l : List ℕ) (hl : ∀ n ∈ l, n % 3 = 1) : l.prod % 3 = 1 := by
      induction l with
      | nil => decide
      | cons n l ih =>
        rw [List.prod_cons, Nat.mul_mod, hl n (List.mem_cons_self ..),
          ih (fun m hm => hl m (List.mem_cons_of_mem _ hm))]
    have he := prod_one _ hone
    rw [Nat.prod_primeFactorsList hN, hmod] at he
    omega
  obtain ⟨p,hp,hpmod⟩ := hfactor
  refine ⟨p, Nat.prime_of_mem_primeFactorsList hp, hpmod, ?_⟩
  by_contra hn
  have hp_dvd_M : p ∣ M :=
    Nat.dvd_factorial (Nat.prime_of_mem_primeFactorsList hp).pos (by omega)
  have hp_dvd_3M := dvd_mul_of_dvd_right hp_dvd_M 3
  have hp_dvd_N := Nat.dvd_of_mem_primeFactorsList hp
  have hp_dvd_1 : p ∣ 1 := by
    have h := Nat.dvd_sub hp_dvd_3M hp_dvd_N
    have hdiff : 3*M-N = 1 := by dsimp [N]; omega
    rwa [hdiff] at h
  exact (Nat.prime_of_mem_primeFactorsList hp).ne_one (Nat.dvd_one.mp hp_dvd_1)



end FourCubes.Minimum

end
