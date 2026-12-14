-- Prove2me | solution 1 for LastDigitPaper.Series.geometric_local
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T17:13:16.947855+00:00
-- url     : https://prove2.me/submissions/5b2dcd1f-fabc-4e3c-8c9f-22c738ee7e30

import Mathlib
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
# Sieve generating functions (R45 onward)

This module keeps the displayed base-prime series separate from the corrected
residue-class von Mangoldt series.
-/

open Complex DirichletCharacter ArithmeticFunction

namespace LastDigitPaper.Series









































































end LastDigitPaper.Series


/-!
# Sieve generating functions (R45 onward)

This module keeps the displayed base-prime series separate from the corrected
residue-class von Mangoldt series.
-/

open Complex DirichletCharacter ArithmeticFunction


















open LastDigitPaper.Series


lemma solution (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    ∑' k : ℕ, (Real.log (p : ℕ) : ℂ) * (((p : ℂ) ^ (-s)) ^ (k + 1)) =
      (Real.log (p : ℕ) : ℂ) / ((p : ℂ) ^ s - 1) := by
  have hx : ‖(p : ℂ) ^ (-s)‖ < 1 :=
    (norm_prime_cpow_le_one_half p hs).trans_lt (by norm_num)
  have hg : ∑' k : ℕ, ((p : ℂ) ^ (-s)) ^ (k + 1) =
      (p : ℂ) ^ (-s) * (1 - (p : ℂ) ^ (-s))⁻¹ := by
    calc
      _ = (p : ℂ) ^ (-s) * ∑' k : ℕ, ((p : ℂ) ^ (-s)) ^ k := by
        simp_rw [pow_succ']
        exact (tsum_mul_left (a := (p : ℂ) ^ (-s))
          (f := fun k : ℕ => ((p : ℂ) ^ (-s)) ^ k))
      _ = _ := by rw [tsum_geometric_of_norm_lt_one hx]
  rw [show ∑' k : ℕ, (Real.log (p : ℕ) : ℂ) * (((p : ℂ) ^ (-s)) ^ (k + 1)) =
      (Real.log (p : ℕ) : ℂ) * ∑' k : ℕ, (((p : ℂ) ^ (-s)) ^ (k + 1)) by
        exact (tsum_mul_left (a := (Real.log (p : ℕ) : ℂ))
          (f := fun k : ℕ => (((p : ℂ) ^ (-s)) ^ (k + 1))))]
  rw [hg, Complex.cpow_neg]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast p.prop.pos.ne'
  have hne : (p : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp)
  field_simp [hp, hne]
