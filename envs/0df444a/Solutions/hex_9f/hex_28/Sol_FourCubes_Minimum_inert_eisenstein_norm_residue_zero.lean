-- Prove2me | solution 1 for FourCubes.Minimum.inert_eisenstein_norm_residue_zero
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:33:22.691552+00:00
-- url     : https://prove2.me/submissions/7f317884-0818-488e-b8fa-ef2ed325edd9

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

private theorem inert_no_cube_root (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2)
    (x : ZMod p) (hx : x^3 = 1) : x = 1 := by
  have hx0 : x ≠ 0 := by
    intro hz
    simp [hz] at hx
  have h := ZMod.pow_card_sub_one_eq_one hx0
  have hindex : p-1 = 3*(p/3)+1 := by omega
  simpa only [hindex, pow_add, pow_mul, hx, one_pow, one_mul, pow_one] using h

/-- The Eisenstein norm is anisotropic over the residue field of a
prime congruent to 2 modulo 3. -/
theorem _root_.solution (p : ℕ) [Fact p.Prime] (hp : p % 3 = 2)
    (a b : ZMod p) (h : a^2-a*b+b^2 = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · exact ⟨mul_self_eq_zero.mp (by simpa [hb, pow_two] using h), hb⟩
  · let x := -a/b
    have hx : x^2+x+1 = 0 := by
      dsimp [x]
      field_simp [hb]
      linear_combination h
    have hx3 : x^3 = 1 := by linear_combination (x-1)*hx
    have hx1 := inert_no_cube_root p hp x hx3
    have h3 : (3 : ZMod p) = 0 := by
      have hsum : (1 : ZMod p)^2+1+1 = 0 := hx1 ▸ hx
      linear_combination hsum
    have hd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h <;> omega













end FourCubes.Minimum

end
