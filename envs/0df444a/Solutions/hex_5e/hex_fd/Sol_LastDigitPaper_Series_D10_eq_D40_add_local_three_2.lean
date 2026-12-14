-- Prove2me | solution 2 for LastDigitPaper.Series.D10_eq_D40_add_local_three
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:23:00.592363+00:00
-- url     : https://prove2.me/submissions/922c1449-5d75-469a-9253-8171507e7d48

import Mathlib
import Definitions.hex_4c.hex_8d.Def_Paper_Series_Defs
import Theorems.hex_c0.hex_86.Thm_LastDigitPaper_Series_local_norm_le_two_mul_norm_term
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



private theorem sum_singleton_local (p : Nat.Primes) (s : ℂ) :
    (∑' q : Nat.Primes, if (q : ℕ) = (p : ℕ) then zetaLocal q s else 0) = zetaLocal p s := by
  let f : Nat.Primes → ℂ := fun q => if (q : ℕ) = (p : ℕ) then zetaLocal q s else 0
  have hf : ∀ q : Nat.Primes, q ≠ p → f q = 0 := by
    intro q hq
    by_cases h : (q : ℕ) = (p : ℕ)
    · have heq : q = p := (Nat.Primes.coe_nat_inj q p).mp h
      exact (hq heq).elim
    · exact if_neg h
  simpa [f] using @tsum_eq_single ℂ Nat.Primes _ _ (SummationFilter.unconditional Nat.Primes)
    (SummationFilter.instLeAtTopUnconditional Nat.Primes) f p hf

private lemma summable_singleton_local (m : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => if (p : ℕ) = m then zetaLocal p s else 0) := by
  refine Summable.of_norm_bounded (f := fun p : Nat.Primes =>
    if (p : ℕ) = m then zetaLocal p s else 0) (g := fun p => ‖zetaLocal p s‖)
    (summable_zetaLocal hs).norm (fun p => ?_)
  split_ifs <;> simp











private lemma summable_D40_local {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => if 5 < (p : ℕ) then zetaLocal p s else 0) := by
  refine Summable.of_norm_bounded (f := fun p : Nat.Primes =>
    if 5 < (p : ℕ) then zetaLocal p s else 0) (g := fun p => ‖zetaLocal p s‖)
    (summable_zetaLocal hs).norm (fun p => ?_)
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
    D10 s = D40 s + zetaLocal ⟨3, by norm_num⟩ s := by
  calc
    D10 s = ∑' p : Nat.Primes,
        ((if 5 < (p : ℕ) then zetaLocal p s else 0) +
          if (p : ℕ) = 3 then zetaLocal p s else 0) := by
      unfold D10
      refine tsum_congr (fun p => ?_)
      change (if (p : ℕ) = 2 ∨ (p : ℕ) = 5 then 0 else zetaLocal p s) = _
      by_cases h : 5 < (p : ℕ)
      · have h3 : (p : ℕ) ≠ 3 := by omega
        have h25 : ¬ ((p : ℕ) = 2 ∨ (p : ℕ) = 5) := by omega
        simp [h, h3, h25]
      · have hp2 : 2 ≤ (p : ℕ) := p.prop.two_le
        have hp4 : (p : ℕ) ≠ 4 := by
          intro h4
          have hp := p.prop
          rw [h4] at hp
          norm_num at hp
        by_cases h3 : (p : ℕ) = 3
        · simp [h3]
        · have h25 : (p : ℕ) = 2 ∨ (p : ℕ) = 5 := by omega
          simp [h, h3, h25]
    _ = (∑' p : Nat.Primes, if 5 < (p : ℕ) then zetaLocal p s else 0) +
        ∑' p : Nat.Primes, if (p : ℕ) = 3 then zetaLocal p s else 0 :=
      Summable.tsum_add (summable_D40_local hs) (summable_singleton_local 3 hs)
    _ = D40 s + zetaLocal ⟨3, by norm_num⟩ s := by
      rw [sum_singleton_local ⟨3, by norm_num⟩]
      rfl
