-- Prove2me | solution 2 for LastDigitPaper.Series.R47_baseD_partition
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:25:10.448753+00:00
-- url     : https://prove2.me/submissions/c6367d04-8f18-477f-a97f-b4b09ed029a5

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs
import Theorems.hex_c0.hex_86.Thm_LastDigitPaper_Series_local_norm_le_two_mul_norm_term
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
# Sieve generating functions (R45 onward)

This module keeps the displayed base-prime series separate from the corrected
residue-class von Mangoldt series.
-/

open Complex DirichletCharacter ArithmeticFunction

namespace LastDigitPaper.Series





























/-- The full prime-geometric summands are summable for `Re(s) > 1`. -/
lemma summable_zetaLocal {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => zetaLocal p s) := by
  have hmajor : Summable (fun p : Nat.Primes =>
      2 * ‖LSeries.term (fun n => (Λ n : ℂ)) s (p : ℕ)‖) := by
    have h := (LSeriesSummable_vonMangoldt hs).norm
    unfold Nat.Primes
    simpa only [Function.comp_def] using
      ((h.mul_left (2 : ℝ)).subtype (fun x : ℕ => x.Prime))
  exact Summable.of_norm_bounded hmajor (fun p => local_norm_le_two_mul_norm_term p hs)





































private lemma summable_baseD_local (u : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes =>
      if 5 < (p : ℕ) ∧ (p : ℕ) % 10 = u % 10 then zetaLocal p s else 0) := by
  refine Summable.of_norm_bounded (f := fun p : Nat.Primes =>
    if 5 < (p : ℕ) ∧ (p : ℕ) % 10 = u % 10 then zetaLocal p s else 0)
    (g := fun p => ‖zetaLocal p s‖) (summable_zetaLocal hs).norm (fun p => ?_)
  split_ifs <;> simp





end LastDigitPaper.Series


/-!
# Sieve generating functions (R45 onward)

This module keeps the displayed base-prime series separate from the corrected
residue-class von Mangoldt series.
-/

open Complex DirichletCharacter ArithmeticFunction






































































open LastDigitPaper.Series


theorem solution {s : ℂ} (hs : 1 < s.re) :
    baseD 1 s + baseD 3 s + baseD 7 s + baseD 9 s = D40 s := by
  let f : ℕ → Nat.Primes → ℂ := fun u p =>
    if 5 < (p : ℕ) ∧ (p : ℕ) % 10 = u % 10 then zetaLocal p s else 0
  have hf (u : ℕ) : Summable (f u) := summable_baseD_local u hs
  have h13 : baseD 1 s + baseD 3 s = ∑' p : Nat.Primes, (f 1 p + f 3 p) :=
    ((hf 1).tsum_add (hf 3)).symm
  have h79 : baseD 7 s + baseD 9 s = ∑' p : Nat.Primes, (f 7 p + f 9 p) :=
    ((hf 7).tsum_add (hf 9)).symm
  have hjoin : (∑' p : Nat.Primes, (f 1 p + f 3 p)) + (∑' p : Nat.Primes, (f 7 p + f 9 p)) =
      ∑' p : Nat.Primes, ((f 1 p + f 3 p) + (f 7 p + f 9 p)) :=
    (((hf 1).add (hf 3)).tsum_add ((hf 7).add (hf 9))).symm
  calc
    baseD 1 s + baseD 3 s + baseD 7 s + baseD 9 s =
        (baseD 1 s + baseD 3 s) + (baseD 7 s + baseD 9 s) := add_assoc _ _ _
    _ = (∑' p : Nat.Primes, (f 1 p + f 3 p)) + (∑' p : Nat.Primes, (f 7 p + f 9 p)) :=
      congrArg₂ (· + ·) h13 h79
    _ = ∑' p : Nat.Primes, ((f 1 p + f 3 p) + (f 7 p + f 9 p)) := hjoin
    _ = D40 s := by
      unfold D40
      refine tsum_congr (fun p => ?_)
      dsimp [f]
      by_cases h5 : 5 < (p : ℕ)
      · have hc : (p : ℕ).Coprime 10 := by
          rw [show (10 : ℕ) = 2 * 5 by norm_num]
          exact Nat.Coprime.mul_right
            ((Nat.coprime_primes p.prop Nat.prime_two).mpr (by omega))
            ((Nat.coprime_primes p.prop (by norm_num)).mpr (by omega))
        have hd := (PrimeEndings.Digits.R2 (p : ℕ)).mpr hc
        rcases hd with h | h | h | h <;> simp [h5, h]
      · simp [h5]
