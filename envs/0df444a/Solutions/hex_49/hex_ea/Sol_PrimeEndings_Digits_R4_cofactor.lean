-- Prove2me | solution 1 for PrimeEndings.Digits.R4_cofactor
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T17:10:37.970158+00:00
-- url     : https://prove2.me/submissions/fc8b8c4f-34dd-4b6c-a4ec-cc57f86ced38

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
# Digits and cofactors (R2–R6, R15–R17)

The arithmetic proofs are adapted from the supplied `prime-endings` development.
-/

theorem pe_h_cop10 (n : ℕ) : Nat.Coprime n 10 ↔ ¬ 2 ∣ n ∧ ¬ 5 ∣ n := by
  constructor
  · intro h
    refine ⟨fun h2 => ?_, fun h5 => ?_⟩
    · exact absurd (Nat.Coprime.coprime_dvd_left h2 h) (by decide)
    · exact absurd (Nat.Coprime.coprime_dvd_left h5 h) (by decide)
  · rintro ⟨h2, h5⟩
    have a : Nat.Coprime n 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr h2).symm
    have b : Nat.Coprime n 5 := ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h5).symm
    show Nat.Coprime n (2 * 5)
    exact Nat.Coprime.mul_right a b

theorem pe_h_fourth {p : ℕ} (hp : Nat.Coprime p 10) : p ^ 4 % 10 = 1 := by
  have h := (pe_h_cop10 p).mp hp
  have hr : p % 10 = 1 ∨ p % 10 = 3 ∨ p % 10 = 7 ∨ p % 10 = 9 := by omega
  rw [Nat.pow_mod]
  rcases hr with hr | hr | hr | hr <;> rw [hr] <;> norm_num

theorem pe_h_cof4 {p : ℕ} (hp : Nat.Coprime p 10) (k : ℕ) :
    k % 10 = (p * k % 10) * p ^ 3 % 10 := by
  have h4 := pe_h_fourth hp
  calc k % 10 = (p ^ 4 * k) % 10 := by rw [Nat.mul_mod, h4, one_mul, Nat.mod_mod]
    _ = (p * k * p ^ 3) % 10 := by congr 1; ring
    _ = (p * k % 10) * p ^ 3 % 10 := by rw [Nat.mod_mul_mod]


theorem solution {p : ℕ} (hp : Nat.Coprime p 10) (k : ℕ) :
    k % 10 = (p * k % 10) * p ^ 3 % 10 := by
  exact pe_h_cof4 hp k
