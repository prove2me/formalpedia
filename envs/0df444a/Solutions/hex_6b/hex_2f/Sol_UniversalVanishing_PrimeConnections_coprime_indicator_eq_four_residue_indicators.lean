-- Prove2me | solution 1 for UniversalVanishing.PrimeConnections.coprime_indicator_eq_four_residue_indicators
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:11:07.329652+00:00
-- url     : https://prove2.me/submissions/4b031e5a-7994-426a-9f27-331257827330

import Mathlib
import Theorems.hex_e6.hex_03.Thm_PrimeEndings_Digits_R2
namespace LastDigitPaper
end LastDigitPaper
namespace PrimeEndings
end PrimeEndings
namespace UniversalVanishing
end UniversalVanishing
namespace ZeroCriteria
end ZeroCriteria
namespace analyticOrderAt
end analyticOrderAt
namespace prime_mod30
end prime_mod30
namespace primesSpec
end primesSpec
namespace LastDigitPaper.Contour
end LastDigitPaper.Contour
namespace LastDigitPaper.Moments
end LastDigitPaper.Moments
namespace LastDigitPaper.Series
end LastDigitPaper.Series
namespace LastDigitPaper.Zeta
end LastDigitPaper.Zeta
namespace PrimeEndings.Digits
end PrimeEndings.Digits
namespace PrimeEndings.Wheel30
end PrimeEndings.Wheel30
namespace PrimeEndings.ZetaBridge
end PrimeEndings.ZetaBridge
namespace UniversalVanishing.ContourBounds
end UniversalVanishing.ContourBounds
namespace UniversalVanishing.ExplicitFormula
end UniversalVanishing.ExplicitFormula
namespace UniversalVanishing.Normalization
end UniversalVanishing.Normalization
namespace UniversalVanishing.PrimeConnections
end UniversalVanishing.PrimeConnections
namespace ZeroCriteria.onCriticalLine_of_riemannHypothesis
end ZeroCriteria.onCriticalLine_of_riemannHypothesis
namespace LastDigitPaper.Contour.ClosedRectangle
end LastDigitPaper.Contour.ClosedRectangle
namespace LastDigitPaper.Contour.IsSievePrime
end LastDigitPaper.Contour.IsSievePrime
namespace LastDigitPaper.Contour.OpenRectangle
end LastDigitPaper.Contour.OpenRectangle
namespace LastDigitPaper.Contour.correctionPoint
end LastDigitPaper.Contour.correctionPoint
namespace LastDigitPaper.Contour.twoPiIInv
end LastDigitPaper.Contour.twoPiIInv
namespace LastDigitPaper.Moments.Admissibility
end LastDigitPaper.Moments.Admissibility
namespace LastDigitPaper.Moments.D40Continuation
end LastDigitPaper.Moments.D40Continuation
namespace LastDigitPaper.Moments.auxiliary
end LastDigitPaper.Moments.auxiliary
namespace LastDigitPaper.Moments.auxiliaryCorrectionIndices
end LastDigitPaper.Moments.auxiliaryCorrectionIndices
namespace LastDigitPaper.Moments.factor
end LastDigitPaper.Moments.factor
namespace LastDigitPaper.Moments.finiteD40
end LastDigitPaper.Moments.finiteD40
namespace LastDigitPaper.Moments.principalPoles
end LastDigitPaper.Moments.principalPoles
namespace LastDigitPaper.Moments.residuePoles
end LastDigitPaper.Moments.residuePoles
namespace LastDigitPaper.Series.copLambda
end LastDigitPaper.Series.copLambda
namespace LastDigitPaper.Series.residueD
end LastDigitPaper.Series.residueD
namespace LastDigitPaper.Series.zetaLocal
end LastDigitPaper.Series.zetaLocal
namespace PrimeEndings.Wheel30.survives
end PrimeEndings.Wheel30.survives
namespace UniversalVanishing.ExplicitFormula.normalizedPsi
end UniversalVanishing.ExplicitFormula.normalizedPsi
namespace UniversalVanishing.ExplicitFormula.zeroTerm
end UniversalVanishing.ExplicitFormula.zeroTerm
namespace UniversalVanishing.PrimeConnections.coprimePsi
end UniversalVanishing.PrimeConnections.coprimePsi
namespace UniversalVanishing.PrimeConnections.psiSelect
end UniversalVanishing.PrimeConnections.psiSelect
namespace UniversalVanishing.PrimeConnections.residuePsi
end UniversalVanishing.PrimeConnections.residuePsi
namespace UniversalVanishing.PrimeConnections.truncatedD10
end UniversalVanishing.PrimeConnections.truncatedD10
namespace UniversalVanishing.PrimeConnections.truncatedResidueD
end UniversalVanishing.PrimeConnections.truncatedResidueD
namespace LastDigitPaper.Moments.Admissibility.correctionIndexSet
end LastDigitPaper.Moments.Admissibility.correctionIndexSet
namespace LastDigitPaper.Moments.Admissibility.correctionIndices
end LastDigitPaper.Moments.Admissibility.correctionIndices

/-!
# Digits and cofactors (R2–R6, R15–R17)

The arithmetic proofs are adapted from the supplied `prime-endings` development.
-/

namespace PrimeEndings.Digits

/-- R2's forward calculation: a unit modulo 10 has an allowed last digit. -/
lemma unit_digit {p : ℕ} (hp : Nat.Coprime p 10) :
    p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by
  have h : Nat.gcd (p % 10) 10 = 1 := by
    rw [← Nat.gcd_rec]; exact (Nat.coprime_comm.mp hp)
  have hlt : p % 10 < 10 := Nat.mod_lt _ (by norm_num)
  interval_cases (p % 10) <;> simp_all



























end PrimeEndings.Digits


/-!
# Exact finite connections to π and ψ

This module separates two facts:

* universal zero-count/moment vanishing is *equivalent* to RH/GRH;
* the finite Dirichlet-sum, Chebyshev and sieve identities below are exact and
  unconditional.

It does not infer a square-root error estimate for ψ or π: that would require
the separate explicit formula, contour tails, and convergence analysis.
-/

open ArithmeticFunction DirichletCharacter Real Finset
open scoped Nat.Prime Chebyshev Topology Interval Classical


open LastDigitPaper.Series















open UniversalVanishing.PrimeConnections


lemma solution {R : Type*} [Ring R]
    (f : ℕ → R) (n : ℕ) :
    (if n.Coprime 10 then f n else 0) =
      (if n % 10 = 1 then f n else 0) + (if n % 10 = 3 then f n else 0) +
        (if n % 10 = 7 then f n else 0) + (if n % 10 = 9 then f n else 0) := by
  have hlt : n % 10 < 10 := Nat.mod_lt _ (by norm_num)
  have hdigits : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨
      n % 10 = 4 ∨ n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨
      n % 10 = 9 := by omega
  by_cases hc : n.Coprime 10
  · have hu := PrimeEndings.Digits.unit_digit hc
    rcases hdigits with h | h | h | h | h | h | h | h | h | h <;> simp_all
  · have hu : ¬ (n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 7 ∨ n % 10 = 9) := by
      intro hu
      exact hc ((PrimeEndings.Digits.R2 n).mp hu)
    rcases hdigits with h | h | h | h | h | h | h | h | h | h <;> simp_all
