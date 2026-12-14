-- Prove2me | solution 1 for FourCubes.Eisenstein.integerRing_lambda_prime
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:16:47.605409+00:00
-- url     : https://prove2.me/submissions/a2cb3682-1f31-4534-8965-e72d3e23c7de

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














































private theorem integerRingNorm_eq_norm (x : IntegerRing) : integerRingNorm x = x.norm := by
  change x.re^2 - x.re*x.im + x.im^2 = x.norm
  rw [QuadraticAlgebra.norm_def]
  ring

theorem _root_.solution : Prime (1 - (QuadraticAlgebra.omega : IntegerRing)) := by
  let lam : IntegerRing := 1 - QuadraticAlgebra.omega
  have hl : integerRingNorm lam = 3 := by decide
  change Prime lam
  apply (UniqueFactorizationMonoid.irreducible_iff_prime (α := IntegerRing)).mp
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hn : integerRingNorm lam * integerRingNorm (↑u⁻¹ : IntegerRing) = 1 := by
      rw [← integerRingNorm_mul, ← hu, Units.mul_inv]
      rfl
    rw [hl] at hn
    omega
  · intro a b hab
    have he : integerRingNorm a * integerRingNorm b = 3 := by
      rw [← integerRingNorm_mul, ← hab, hl]
    have ha := integerRingNorm_nonneg a
    have hb := integerRingNorm_nonneg b
    have hd : (integerRingNorm a).natAbs ∣ 3 := by
      simpa using
        (Int.natAbs_dvd_natAbs.mpr (show integerRingNorm a ∣ (3 : ℤ) from ⟨_, he.symm⟩))
    have unitOfNorm (x : IntegerRing) (h : integerRingNorm x = 1) : IsUnit x :=
      Unitary.isUnit_coe (U := ⟨x, QuadraticAlgebra.mem_unitary (by rwa [← integerRingNorm_eq_norm])⟩)
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd with h | h
    · exact Or.inl (unitOfNorm a (by omega))
    · have ha3 : integerRingNorm a = 3 := by omega
      rw [ha3] at he
      exact Or.inr (unitOfNorm b (by omega))
























end Eisenstein
end FourCubes

end
