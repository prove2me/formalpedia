-- Prove2me | solution 1 for LastDigitPaper.Moments.Admissibility.exists_admissible_moment_rectangle
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:46:07.157506+00:00
-- url     : https://prove2.me/submissions/50cfef3a-c2b7-4a6c-ae1a-bf045bd6d950

import Mathlib
import Definitions.hex_74.hex_9e.Def_Paper_AdmissibilityFiniteIndices_Defs
import Definitions.hex_77.hex_c6.Def_Paper_Admissibility_Defs
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_25.hex_16.Thm_LastDigitPaper_Moments_Admissibility_exists_rectangle_avoiding
import Theorems.hex_16.hex_81.Thm_LastDigitPaper_Moments_Admissibility_finite_closedRectangle_momentSingularities
import Theorems.hex_f7.hex_3a.Thm_LastDigitPaper_Moments_Admissibility_isCompact_closedRectangle
import Theorems.hex_87.hex_40.Thm_LastDigitPaper_Moments_Admissibility_mem_zeroIndices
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
# Finite data and admissible rectangles for the corrected moments

This module supplies finite zero/correction-index lists from isolated zeros.  Its
rectangle construction avoids every relevant singularity on a bounded closed
rectangle, without a numerical perturbation or a zero-free assumption.
-/

open Complex Filter Set
open scoped Topology Interval Classical

namespace LastDigitPaper.Moments.Admissibility

open LastDigitPaper.Moments LastDigitPaper.Contour







































end LastDigitPaper.Moments.Admissibility


/-!
# Finite data and admissible rectangles for the corrected moments

This module supplies finite zero/correction-index lists from isolated zeros.  Its
rectangle construction avoids every relevant singularity on a bounded closed
rectangle, without a numerical perturbation or a zero-free assumption.
-/

open Complex Filter Set
open scoped Topology Interval Classical


open LastDigitPaper.Moments LastDigitPaper.Contour



































open LastDigitPaper.Moments.Admissibility


theorem solution {ρ : ℂ}
    (hleft : 1 / 2 < ρ.re) (hright : ρ.re < 1) :
    ∃ z w : ℂ, (z.re < w.re ∧ z.im < w.im) ∧
      (1 / 2 < z.re ∧ w.re < 1) ∧ ρ ∈ OpenRectangle z w ∧
      (∀ x ∈ RectangleBoundary z w,
        riemannZeta x ≠ 0 ∧ x ≠ 1 ∧ ∀ p k, IsSievePrime p → factor (p, k) x ≠ 0) ∧
      (riemannZeta ρ = 0 → ρ ∈ zeroIndices z w) := by
  let T := |ρ.im| + 1
  have hc : -T < ρ.im := by
    dsimp [T]
    linarith [neg_abs_le ρ.im, abs_nonneg ρ.im]
  have hd : ρ.im < T := by
    dsimp [T]
    linarith [le_abs_self ρ.im]
  have hfin : ((Set.Icc (1 / 2 : ℝ) 1 ×ℂ Set.Icc (-T) T) ∩
      {x | MomentSingularity x}).Finite :=
    finite_closedRectangle_momentSingularities (isCompact_closedRectangle _ _ _ _)
  obtain ⟨z, w, hzwre, hzwy, hρ, hbounds, _hsub, havoid⟩ :=
    exists_rectangle_avoiding hfin hleft hright hc hd
  refine ⟨z, w, ⟨hzwre, hzwy⟩, ⟨hbounds.1.1.1, hbounds.1.2.2⟩, hρ, ?_, ?_⟩
  · intro x hx
    have hsing := havoid x hx
    change ¬MomentSingularity x at hsing
    refine ⟨?_, ?_, ?_⟩
    · intro hz
      exact hsing (Or.inr (Or.inl hz))
    · intro hOne
      exact hsing (Or.inl hOne)
    · intro p k hp hfactor
      exact hsing (Or.inr (Or.inr ⟨p, k, hp, hfactor⟩))
  · intro hzero
    apply mem_zeroIndices.mpr
    refine ⟨hρ, hzero, ?_⟩
    intro hOne
    rw [hOne] at hright
    norm_num at hright
