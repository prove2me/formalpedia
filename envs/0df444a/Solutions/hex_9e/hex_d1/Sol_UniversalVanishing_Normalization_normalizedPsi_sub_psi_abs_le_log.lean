-- Prove2me | solution 1 for UniversalVanishing.Normalization.normalizedPsi_sub_psi_abs_le_log
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:23:09.782497+00:00
-- url     : https://prove2.me/submissions/db568dd7-95e4-4e33-95fd-9203484a6d47

import Mathlib
import Definitions.hex_17.hex_3f.Def_UniversalVanishing_ExplicitFormula_Defs
import Definitions.hex_4e.hex_34.Def_UniversalVanishing_ExplicitWindowFinset_Defs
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
# Normalization lemmas and individual zero-term estimates

All results here are constructive consequences of the zero-window definitions
and established Chebyshev facts.  E4/E5 are not used.
-/

open Complex Filter Set ArithmeticFunction
open scoped Topology Nat.Prime Chebyshev Classical

namespace UniversalVanishing.Normalization

open ZeroCriteria UniversalVanishing.ExplicitFormula













end UniversalVanishing.Normalization


/-!
# Normalization lemmas and individual zero-term estimates

All results here are constructive consequences of the zero-window definitions
and established Chebyshev facts.  E4/E5 are not used.
-/

open Complex Filter Set ArithmeticFunction
open scoped Topology Nat.Prime Chebyshev Classical


open ZeroCriteria UniversalVanishing.ExplicitFormula





open UniversalVanishing.Normalization


lemma solution {x : ℝ} (hx : 2 ≤ x) :
    |normalizedPsi x - Chebyshev.psi x| ≤ Real.log x := by
  have hx0 : 0 ≤ x := by positivity
  have hlog : (Λ ⌊x⌋₊) ≤ Real.log x := by
    calc
      (Λ ⌊x⌋₊) ≤ Real.log ⌊x⌋₊ := vonMangoldt_le_log
      _ ≤ Real.log x := by
        apply Real.log_le_log
        · have hpos : 0 < ⌊x⌋₊ := by
            rw [Nat.floor_pos]
            linarith
          exact_mod_cast hpos
        · exact Nat.floor_le hx0
  unfold normalizedPsi
  by_cases hc : ∃ n : ℕ, x = (n : ℝ) ∧ IsPrimePow n
  · rw [if_pos hc, sub_sub_cancel_left, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Λ ⌊x⌋₊) / 2)]
    calc
      (Λ ⌊x⌋₊) / 2 ≤ Real.log x / 2 :=
        div_le_div_of_nonneg_right (c := (2 : ℝ)) hlog (by norm_num)
      _ ≤ Real.log x := by
        have hnonneg : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        linarith
  · rw [if_neg hc, sub_sub_cancel_left, neg_zero, abs_zero]
    exact Real.log_nonneg (by linarith)
