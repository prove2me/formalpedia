-- Prove2me | solution 1 for LastDigitPaper.Moments.nonzero_of_mem_off_residuePoles
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:52:59.966958+00:00
-- url     : https://prove2.me/submissions/c9c11b05-0912-460c-8f69-44dc043da537

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_d7.hex_28.Thm_LastDigitPaper_Moments_factor_zero_iff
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




















































































































lemma open_of_closed_of_not_boundary {z w x : ℂ}
    (hc : x ∈ ClosedRectangle z w) (hb : x ∉ RectangleBoundary z w) :
    x ∈ OpenRectangle z w := by
  by_contra ho
  exact hb ⟨hc, ho⟩


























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

lemma solution {K Z _K : Finset ℂ} {Kidx : Finset (ℕ × ℤ)} {z w : ℂ}
    (hK : ∀ p k, (p, k) ∈ Kidx ↔ IsSievePrime p ∧ correctionPoint p k ∈ OpenRectangle z w)
    (hZ : ∀ ρ, ρ ∈ Z ↔ ρ ∈ OpenRectangle z w ∧ riemannZeta ρ = 0 ∧ ρ ≠ 1)
    (hB : ∀ x ∈ RectangleBoundary z w,
      riemannZeta x ≠ 0 ∧ x ≠ 1 ∧ ∀ p k, IsSievePrime p → factor (p, k) x ≠ 0)
    {x : ℂ} (hx : x ∈ ClosedRectangle z w \ (residuePoles Z K Kidx z w : Set ℂ)) :
    x ≠ 1 ∧ riemannZeta x ≠ 0 ∧ ∀ p k, IsSievePrime p → factor (p, k) x ≠ 0 := by
  have hxC := hx.1
  have hnotP := hx.2
  by_cases hb : x ∈ RectangleBoundary z w
  · exact ⟨(hB x hb).2.1, (hB x hb).1, (hB x hb).2.2⟩
  · have hxOpen := open_of_closed_of_not_boundary hxC hb
    have hx1 : x ≠ 1 := by
      intro h
      subst x
      apply hnotP
      apply Finset.mem_union_right
      simp [principalPoles, hxOpen]
    have hz : riemannZeta x ≠ 0 := by
      intro hz
      have hzmem : x ∈ Z := (hZ x).mpr ⟨hxOpen, hz, hx1⟩
      exact hnotP (Finset.mem_union_left (principalPoles z w)
        (Finset.mem_union_left (correctionImage Kidx) hzmem))
    refine ⟨hx1, hz, ?_⟩
    intro p k hp hf
    obtain ⟨l, hl⟩ := (factor_zero_iff hp k x).mp hf
    have hKl : (p, l) ∈ Kidx := (hK p l).mpr ⟨hp, by rw [← hl]; exact hxOpen⟩
    apply hnotP
    apply Finset.mem_union_left
    apply Finset.mem_union_right
    exact hl.symm ▸ Finset.mem_image.mpr ⟨(p, l), hKl, rfl⟩
