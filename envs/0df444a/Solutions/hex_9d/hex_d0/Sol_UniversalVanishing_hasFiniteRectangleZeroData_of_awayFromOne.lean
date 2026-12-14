-- Prove2me | solution 1 for UniversalVanishing.hasFiniteRectangleZeroData_of_awayFromOne
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:39:15.736422+00:00
-- url     : https://prove2.me/submissions/7d6fccc8-a5d4-4fa6-b168-f65aa1820761

import Mathlib
import Definitions.hex_af.hex_bc.Def_UniversalVanishing_Counts_Defs
import Definitions.hex_cd.hex_0a.Def_ZeroCriteria_Defs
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
# Universal zero-count vanishing

`UniversalCountVanishing` is a condition on *all* finite zero multisets in all
right-half-strip rectangles.  It is not an assertion that the condition holds.
This file proves the nonnegative-count equivalence, and specializes it to RH
and Dirichlet GRH using the existing functional-equation criteria.
-/

open Complex Filter Set
open scoped Topology

namespace UniversalVanishing

open ZeroCriteria



































end UniversalVanishing


/-!
# Universal zero-count vanishing

`UniversalCountVanishing` is a condition on *all* finite zero multisets in all
right-half-strip rectangles.  It is not an assertion that the condition holds.
This file proves the nonnegative-count equivalence, and specializes it to RH
and Dirichlet GRH using the existing functional-equation criteria.
-/

open Complex Filter Set
open scoped Topology


open ZeroCriteria





















open UniversalVanishing


theorem solution {f : ℂ → ℂ}
    (hanalytic : ∀ x, x ≠ 1 → AnalyticAt ℂ f x) (htwo : f (2 : ℂ) ≠ 0) :
    HasFiniteRectangleZeroData f := by
  intro ε hε _ T _hT
  let C : Set ℂ := Set.Icc (1 / 2 + ε) (1 - ε) ×ℂ Set.Icc (-T) T
  have hC : IsCompact C := by
    dsimp [C]
    exact isCompact_Icc.reProdIm isCompact_Icc
  have hcone : C ⊆ {1}ᶜ := by
    intro x hx
    dsimp [C] at hx
    rw [Complex.mem_reProdIm] at hx
    intro heq
    rw [heq] at hx
    norm_num at hx
    have hbound := hx.1.2
    linarith
  have hglobal : AnalyticOnNhd ℂ f {1}ᶜ := by
    intro x hx
    exact hanalytic x (by simpa using hx)
  have hconnected : IsConnected ({1}ᶜ : Set ℂ) :=
    isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _
  have hco : f ⁻¹' {0}ᶜ ∈ codiscreteWithin C :=
    codiscreteWithin_mono hcone
      (hglobal.preimage_zero_mem_codiscreteWithin (x := (2 : ℂ)) htwo
        (by norm_num) hconnected)
  have hclosedZeros : {x ∈ C | f x = 0}.Finite := by
    have hfin := hC.finite_sdiff_of_mem_codiscreteWithin hco
    convert hfin using 1
    ext x
    simp
  have hRectangle_subset : ZeroCriteria.Rectangle ε T ⊆ C := by
    intro x hx
    dsimp [C]
    rw [Complex.mem_reProdIm]
    rcases hx with ⟨hleft, hright, him⟩
    exact ⟨⟨hleft.le, hright.le⟩,
      ⟨(abs_lt.mp him).1.le, (abs_lt.mp him).2.le⟩⟩
  have hfinite : {x ∈ ZeroCriteria.Rectangle ε T | f x = 0}.Finite :=
    hclosedZeros.subset (fun x hx => ⟨hRectangle_subset hx.1, hx.2⟩)
  refine ⟨hfinite.toFinset, ?_⟩
  intro ρ
  constructor
  · intro hmem
    have hz := hfinite.mem_toFinset.mp hmem
    refine ⟨⟨hz.2, ?_, ?_⟩, hz.1⟩
    · have hr := hz.1.1
      linarith
    · have hr := hz.1.2.1
      linarith
  · intro hρ
    exact hfinite.mem_toFinset.mpr ⟨hρ.2, hρ.1.1⟩
