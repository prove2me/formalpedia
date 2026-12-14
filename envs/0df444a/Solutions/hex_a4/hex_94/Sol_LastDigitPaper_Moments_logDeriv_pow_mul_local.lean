-- Prove2me | solution 1 for LastDigitPaper.Moments.logDeriv_pow_mul_local
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T17:11:10.11039+00:00
-- url     : https://prove2.me/submissions/6c56d8f3-e454-4638-b66d-430150d19d38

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
# Corrected contour moments (R50)

E3 supplies the general simple-pole residue theorem. The local pole and weight
computations below are proved. The index set for corrections is `{2,3,5}`, and
integer-index pairs preserve multiplicity at common points (notably at zero).
-/

open Complex Filter Set DirichletCharacter ArithmeticFunction
open scoped Topology Interval Classical

namespace LastDigitPaper.Moments

open LastDigitPaper.Series LastDigitPaper.Contour















































































































































end LastDigitPaper.Moments


/-!
# Corrected contour moments (R50)

E3 supplies the general simple-pole residue theorem. The local pole and weight
computations below are proved. The index set for corrections is `{2,3,5}`, and
integer-index pairs preserve multiplicity at common points (notably at zero).
-/

open Complex Filter Set DirichletCharacter ArithmeticFunction
open scoped Topology Interval Classical


open LastDigitPaper.Series LastDigitPaper.Contour















































































open LastDigitPaper.Moments

lemma solution {ρ z : ℂ} {n : ℕ} {g : ℂ → ℂ}
    (hz : z - ρ ≠ 0) (hg : g z ≠ 0) (hdg : DifferentiableAt ℂ g z) :
    logDeriv (fun w : ℂ => (w - ρ) ^ n * g w) z =
      (n : ℂ) / (z - ρ) + logDeriv g z := by
  have hdf : DifferentiableAt ℂ (fun w : ℂ => w - ρ) z :=
    (differentiableAt_id (x := z)).sub_const ρ
  have hpow : DifferentiableAt ℂ (fun w : ℂ => (w - ρ) ^ n) z := hdf.pow n
  have hln : logDeriv (fun w : ℂ => w - ρ) z = (1 : ℂ) / (z - ρ) := by
    simp [logDeriv_apply]
  calc
    logDeriv (fun w : ℂ => (w - ρ) ^ n * g w) z =
        logDeriv ((fun w : ℂ => w - ρ) ^ n) z + logDeriv g z := by
      apply logDeriv_mul
      · exact pow_ne_zero n hz
      · exact hg
      · exact hpow
      · exact hdg
    _ = n * logDeriv (fun w : ℂ => w - ρ) z + logDeriv g z := by
      exact congrArg (fun a : ℂ => a + logDeriv g z)
        (logDeriv_fun_pow hdf n)
    _ = (n : ℂ) / (z - ρ) + logDeriv g z := by
      rw [hln, mul_one_div]
