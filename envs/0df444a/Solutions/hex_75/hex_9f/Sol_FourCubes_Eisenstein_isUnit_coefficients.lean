-- Prove2me | solution 1 for FourCubes.Eisenstein.isUnit_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:17:16.369846+00:00
-- url     : https://prove2.me/submissions/9451bdd9-41ca-451e-ad22-507c27b1d75f

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm

set_option autoImplicit false


section

/-!
# The Eisenstein norm and congruence direction

The kernel of evaluation at a root of X² + X + 1 modulo d has an element
of least positive norm. Euclidean division shows that this element
generates the kernel. The determinant of two particular multiples gives
the exact norm d without a separate finite-index computation.
-/

namespace FourCubes
namespace Eisenstein










/-- Every unit in the integral Eisenstein basis has one of these six
coefficient pairs. The multiplicative positive norm bounds both entries. -/
theorem _root_.solution {x : Eisenstein ℤ} (hx : IsUnit x) :
    (x.re, x.im) ∈ ([(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)] :
      List (ℤ × ℤ)) := by
  obtain ⟨u, rfl⟩ := hx
  have hn : intNorm (u : Eisenstein ℤ) * intNorm (↑u⁻¹ : Eisenstein ℤ) = 1 := by
    rw [← intNorm_mul, Units.mul_inv]
    rfl
  have hu : IsUnit (intNorm (u : Eisenstein ℤ)) :=
    isUnit_iff_dvd_one.mpr ⟨_, hn.symm⟩
  have habs := Int.isUnit_iff_natAbs_eq.mp hu
  have hn1 : intNorm (u : Eisenstein ℤ) = 1 := by
    have hnon := intNorm_nonneg (u : Eisenstein ℤ)
    omega
  generalize ha : (u : Eisenstein ℤ).re = a at *
  generalize hb : (u : Eisenstein ℤ).im = b at *
  simp only [intNorm, ha, hb] at hn1
  have bound (r s : ℤ) (h : r^2-r*s+s^2 = 1) : -1 ≤ r ∧ r ≤ 1 := by
    have hs : 3*r^2 ≤ 4 := by nlinarith [sq_nonneg (r-2*s)]
    constructor
    · by_contra hn
      have hp : 0 ≤ (r+2)*(r-2) := mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      nlinarith
    · by_contra hn
      have hp : 0 ≤ (r+2)*(r-2) := mul_nonneg (by omega) (by omega)
      nlinarith
  obtain ⟨alo, ahi⟩ := bound a b hn1
  obtain ⟨blo, bhi⟩ := bound b a (by linear_combination hn1)
  interval_cases a <;> interval_cases b <;> (try norm_num at hn1) <;> decide






























































end Eisenstein
end FourCubes

end
