-- Prove2me | solution 1 for UniversalVanishing.ContourBounds.rectangleIntegral_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:33:12.928404+00:00
-- url     : https://prove2.me/submissions/b6460dc2-6a3d-4ec2-9371-54febf16164f

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Theorems.hex_c0.hex_2a.Thm_UniversalVanishing_ContourBounds_norm_integral_horizontal
import Theorems.hex_2c.hex_5f.Thm_UniversalVanishing_ContourBounds_norm_integral_vertical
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
# Rectangular contours and correction lattices

The external residue input lives independently of the sieve series to avoid an
import cycle. The weight `s ^ j` in this and later contour modules is always a
natural power, not the complex-power operator `p ^ s` in a local Euler factor.
-/

open Complex Filter Set
open scoped Topology Interval

namespace LastDigitPaper.Contour

















lemma openRectangle_mem {z w x : ℂ} :
    x ∈ OpenRectangle z w ↔
      (z.re < x.re ∧ x.re < w.re) ∧ (z.im < x.im ∧ x.im < w.im) := by
  simp [OpenRectangle, Complex.mem_reProdIm, and_assoc]

lemma closedRectangle_mem {z w x : ℂ} :
    x ∈ ClosedRectangle z w ↔
      (z.re ≤ x.re ∧ x.re ≤ w.re) ∧ (z.im ≤ x.im ∧ x.im ≤ w.im) := by
  simp [ClosedRectangle, Complex.mem_reProdIm, and_assoc]









end LastDigitPaper.Contour


/-!
# Local contour-tail estimates on a bounded rectangle

These estimates are proved without E4/E5.  They are boundary-length bounds,
not a uniform estimate as the height tends to infinity and not a proof of RH.
-/

open Complex Filter Set
open scoped Topology Interval Classical


open LastDigitPaper.Contour LastDigitPaper.Moments
open LastDigitPaper.Moments.Admissibility UniversalVanishing







open UniversalVanishing.ContourBounds


lemma solution {f : ℂ → ℂ} {z w : ℂ} {M : ℝ}
    (hzw : z.re ≤ w.re ∧ z.im ≤ w.im)     (hbound : ∀ x ∈ RectangleBoundary z w, ‖f x‖ ≤ M) :
    ‖rectangleIntegral f z w‖ ≤ M * (2 * (w.re - z.re) + 2 * (w.im - z.im)) := by
  have boundary_of_closed_not_open {x : ℂ} (hc : x ∈ ClosedRectangle z w)
      (ho : x ∈ OpenRectangle z w → False) : x ∈ RectangleBoundary z w :=
    ⟨hc, ho⟩
  have hpoint_vertical (a : ℝ) (ha : a = z.re ∨ a = w.re) (y : ℝ)
      (hy : z.im ≤ y ∧ y ≤ w.im) :
      (a : ℂ) + y * Complex.I ∈ RectangleBoundary z w := by
    have heq : (a : ℂ) + y * Complex.I = (⟨a, y⟩ : ℂ) := by
      apply Complex.ext <;> simp
    rw [heq]
    rcases ha with rfl | rfl
    · exact boundary_of_closed_not_open
        (closedRectangle_mem.mpr ⟨⟨le_rfl, hzw.1⟩, hy⟩)
        (fun hmem => (lt_irrefl z.re (openRectangle_mem.mp hmem).1.1).elim)
    · exact boundary_of_closed_not_open
        (closedRectangle_mem.mpr ⟨⟨hzw.1, le_rfl⟩, hy⟩)
        (fun hmem => (lt_irrefl w.re (openRectangle_mem.mp hmem).1.2).elim)
  have hpoint_horizontal (a : ℝ) (ha : a = z.im ∨ a = w.im) (x : ℝ)
      (hx : z.re ≤ x ∧ x ≤ w.re) :
      (x : ℂ) + (a : ℂ) * Complex.I ∈ RectangleBoundary z w := by
    have heq : (x : ℂ) + (a : ℂ) * Complex.I = (⟨x, a⟩ : ℂ) := by
      apply Complex.ext <;> simp
    rw [heq]
    rcases ha with rfl | rfl
    · exact boundary_of_closed_not_open
        (closedRectangle_mem.mpr ⟨hx, ⟨le_rfl, hzw.2⟩⟩)
        (fun hmem => (lt_irrefl z.im (openRectangle_mem.mp hmem).2.1).elim)
    · exact boundary_of_closed_not_open
        (closedRectangle_mem.mpr ⟨hx, ⟨hzw.2, le_rfl⟩⟩)
        (fun hmem => (lt_irrefl w.im (openRectangle_mem.mp hmem).2.2).elim)
  have hB := norm_integral_horizontal z.im hzw.1
    (fun x hx1 hx2 => hbound _ (hpoint_horizontal z.im (Or.inl rfl) x ⟨hx1, hx2⟩))
  have hT := norm_integral_horizontal w.im hzw.1
    (fun x hx1 hx2 => hbound _ (hpoint_horizontal w.im (Or.inr rfl) x ⟨hx1, hx2⟩))
  have hR := norm_integral_vertical z w w.re (Or.inr rfl) hzw.2
    (fun y hy1 hy2 => hbound _ (hpoint_vertical w.re (Or.inr rfl) y ⟨hy1, hy2⟩))
  have hL := norm_integral_vertical z w z.re (Or.inl rfl) hzw.2
    (fun y hy1 hy2 => hbound _ (hpoint_vertical z.re (Or.inl rfl) y ⟨hy1, hy2⟩))
  unfold rectangleIntegral
  calc
    _ ≤ ‖(∫ x in z.re..w.re, f (x + z.im * Complex.I)) -
          (∫ x in z.re..w.re, f (x + w.im * Complex.I)) +
          Complex.I • (∫ y in z.im..w.im, f (w.re + y * Complex.I))‖ +
          ‖Complex.I • (∫ y in z.im..w.im, f (z.re + y * Complex.I))‖ :=
      norm_sub_le ((∫ x in z.re..w.re, f (x + z.im * Complex.I)) -
        (∫ x in z.re..w.re, f (x + w.im * Complex.I)) +
          Complex.I • (∫ y in z.im..w.im, f (w.re + y * Complex.I)))
        (Complex.I • (∫ y in z.im..w.im, f (z.re + y * Complex.I)))
    _ ≤ (‖(∫ x in z.re..w.re, f (x + z.im * Complex.I)) -
          (∫ x in z.re..w.re, f (x + w.im * Complex.I))‖ +
          ‖Complex.I • (∫ y in z.im..w.im, f (w.re + y * Complex.I))‖) +
          ‖Complex.I • (∫ y in z.im..w.im, f (z.re + y * Complex.I))‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ ‖(∫ x in z.re..w.re, f (x + z.im * Complex.I))‖ +
          ‖(∫ x in z.re..w.re, f (x + w.im * Complex.I))‖ +
          ‖(∫ y in z.im..w.im, f (w.re + y * Complex.I))‖ +
          ‖(∫ y in z.im..w.im, f (z.re + y * Complex.I))‖ := by
      gcongr
      · exact norm_sub_le _ _
      all_goals simp [Complex.norm_I]
    _ ≤ M * (w.re - z.re) + M * (w.re - z.re) +
          M * (w.im - z.im) + M * (w.im - z.im) := by gcongr
    _ = M * (2 * (w.re - z.re) + 2 * (w.im - z.im)) := by ring
