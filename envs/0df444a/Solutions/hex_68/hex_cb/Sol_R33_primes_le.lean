-- Prove2me | solution 1 for R33_primes_le
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T17:04:32.640171+00:00
-- url     : https://prove2.me/submissions/5c39d764-fd7f-4fd3-a8e3-da85abd8b4fb

import Mathlib
import Definitions.hex_0d.hex_9e.Def_Paper_Defs_Defs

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
# Wheels and finite residue computations (R30–R36)
-/

open PrimeEndings.Wheel30


theorem solution (n : ℕ) :
    Nat.count Nat.Prime n ≤ Nat.count (fun x ↦ x.Prime ∧ survives x) n + 3 := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hsub : (Finset.range n).filter Nat.Prime ⊆
      (Finset.range n).filter (fun x ↦ x.Prime ∧ survives x) ∪ {2, 3, 5} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hs : survives x
    · exact Or.inl ⟨hx.1, hx.2, hs⟩
    · right
      by_contra hne
      push_neg at hne
      apply hs
      have hp := hx.2
      have h2 : ¬ 2 ∣ x := fun h => by rcases hp.eq_one_or_self_of_dvd 2 h with h' | h' <;> omega
      have h3 : ¬ 3 ∣ x := fun h => by rcases hp.eq_one_or_self_of_dvd 3 h with h' | h' <;> omega
      have h5 : ¬ 5 ∣ x := fun h => by rcases hp.eq_one_or_self_of_dvd 5 h with h' | h' <;> omega
      unfold survives
      omega
  calc ((Finset.range n).filter Nat.Prime).card
      ≤ ((Finset.range n).filter (fun x ↦ x.Prime ∧ survives x) ∪ {2, 3, 5}).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.range n).filter (fun x ↦ x.Prime ∧ survives x)).card +
          ({2, 3, 5} : Finset ℕ).card := Finset.card_union_le _ _
    _ ≤ ((Finset.range n).filter (fun x ↦ x.Prime ∧ survives x)).card + 3 :=
        Nat.add_le_add_left (by decide) _
