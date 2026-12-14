-- Prove2me | solution 2 for PrimeEndings.ZetaBridge.R43_real_char_values
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:02:27.204638+00:00
-- url     : https://prove2.me/submissions/91602ffa-77e1-469e-9b74-eab8fb16375b

import Mathlib
import Theorems.hex_9e.hex_45.Thm_PrimeEndings_Digits_R6_generators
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
/-- Casting modulo ten commutes with reduction modulo ten. -/
theorem natCast_mod_ten (n : ℕ) : ((n % 10 : ℕ) : ZMod 10) = (n : ZMod 10) := ZMod.natCast_mod n 10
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
# Elementary real-character checks (R43–R44)
-/

open Complex DirichletCharacter ArithmeticFunction

namespace PrimeEndings.ZetaBridge









end PrimeEndings.ZetaBridge


/-!
# Elementary real-character checks (R43–R44)
-/

open Complex DirichletCharacter ArithmeticFunction






open PrimeEndings.ZetaBridge


theorem solution (χ : DirichletCharacter ℂ 10) (h2 : χ ^ 2 = 1) (hne : χ ≠ 1) :
    χ 3 = -1 ∧ χ 7 = -1 ∧ χ 9 = 1 := by
  have hsq : χ 3 ^ 2 = 1 := by
    rw [← MulChar.pow_apply' χ two_ne_zero, h2]
    exact MulChar.one_apply (IsUnit.of_mul_eq_one (a := (3 : ZMod 10)) 7 (by decide))
  have h3 : χ 3 = -1 := by
    rcases sq_eq_one_iff.mp hsq with h | h
    · exfalso; apply hne
      refine MulChar.ext fun a => ?_
      have hu : Nat.Coprime (a : ZMod 10).val 10 := (ZMod.isUnit_iff_coprime _ 10).mp (by
        simp)
      obtain ⟨⟨k, -, hk⟩, -⟩ := PrimeEndings.Digits.R6_generators _ hu
      have ha : (a : ZMod 10) = 3 ^ k := by
        have hcast := congrArg (fun t : ℕ => (t : ZMod 10)) hk
        simpa [natCast_mod_ten] using hcast.symm
      rw [MulChar.one_apply_coe, ha, map_pow, h, one_pow]
    · exact h
  have h7 : (7 : ZMod 10) = 3 ^ 3 := by decide
  have h9 : (9 : ZMod 10) = 3 ^ 2 := by decide
  refine ⟨h3, ?_, ?_⟩
  · rw [h7, map_pow, h3]; norm_num
  · rw [h9, map_pow, h3]; norm_num
