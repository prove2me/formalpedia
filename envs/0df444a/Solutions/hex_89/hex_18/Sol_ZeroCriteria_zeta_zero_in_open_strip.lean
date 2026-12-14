-- Prove2me | solution 1 for ZeroCriteria.zeta_zero_in_open_strip
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:18:07.170462+00:00
-- url     : https://prove2.me/submissions/26229ac3-9bfe-4cec-90ba-d03bbfee5eca

import Mathlib
import Definitions.hex_cd.hex_0a.Def_ZeroCriteria_Defs
import Theorems.hex_e8.hex_a2.Thm_ZeroCriteria_real_one_sub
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
# Right-half-strip criteria for RH and Dirichlet GRH

The target proved below is an equivalence between absence of zeros in every
rectangle inside the right half critical strip and every nontrivial zero lying
on the critical line. It is a criterion, not a proof of RH or GRH.
-/

namespace ZeroCriteria






























































end ZeroCriteria













/-!
# Right-half-strip criteria for RH and Dirichlet GRH

The target proved below is an equivalence between absence of zeros in every
rectangle inside the right half critical strip and every nontrivial zero lying
on the critical line. It is a criterion, not a proof of RH or GRH.
-/




























open ZeroCriteria


lemma solution {ρ : ℂ} (hzero : riemannZeta ρ = 0)
    (hne : ∀ n : ℕ, ρ ≠ -2 * (n + 1)) (_hpole : ρ ≠ 1) :
    NontrivialZero riemannZeta ρ := by
  have hnonzero : riemannZeta 0 ≠ 0 := by
    rw [riemannZeta_zero]
    norm_num
  have hne0 : ρ ≠ 0 := by
    intro heq
    subst ρ
    exact hnonzero hzero
  have hlt : ρ.re < 1 := by
    by_contra hnot
    have hone : 1 ≤ ρ.re := le_of_not_gt hnot
    exact (riemannZeta_ne_zero_of_one_le_re hone) hzero
  have hpos : 0 < ρ.re := by
    by_contra hnot
    have hre : ρ.re ≤ 0 := le_of_not_gt hnot
    have hgamma : Complex.Gammaℝ ρ ≠ 0 := by
      intro hg
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp hg
      cases n with
      | zero =>
        have hz : ρ = 0 := by simpa using hn
        exact hne0 hz
      | succ n =>
        exact hne n (by simpa [Nat.cast_succ] using hn)
    have hcomp : completedRiemannZeta ρ = 0 := by
      rw [riemannZeta_def_of_ne_zero hne0, div_eq_zero_iff] at hzero
      exact hzero.resolve_right hgamma
    have hne0' : (1 - ρ) ≠ 0 := by
      intro heq
      have hre' := congrArg Complex.re heq
      rw [real_one_sub] at hre'
      simp at hre'
      linarith
    apply (riemannZeta_ne_zero_of_one_le_re (s := 1 - ρ) (by
      rw [real_one_sub]
      linarith))
    calc
      riemannZeta (1 - ρ) = completedRiemannZeta (1 - ρ) / Complex.Gammaℝ (1 - ρ) :=
        riemannZeta_def_of_ne_zero hne0'
      _ = completedRiemannZeta ρ / Complex.Gammaℝ (1 - ρ) := by
        rw [completedRiemannZeta_one_sub ρ]
      _ = 0 := by rw [hcomp, zero_div]
  exact ⟨hzero, hpos, hlt⟩
