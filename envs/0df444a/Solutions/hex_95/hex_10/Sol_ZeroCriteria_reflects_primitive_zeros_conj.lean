-- Prove2me | solution 1 for ZeroCriteria.reflects_primitive_zeros_conj
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:09:50.100016+00:00
-- url     : https://prove2.me/submissions/4402081d-acdb-47a0-abee-b375ffe2a160

import Mathlib
import Definitions.hex_cd.hex_0a.Def_ZeroCriteria_Defs
import Theorems.hex_37.hex_e4.Thm_ZeroCriteria_completedLFunction_eq_zero_iff
import Theorems.hex_c1.hex_a6.Thm_ZeroCriteria_dirichlet_LFunction_conj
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


lemma solution {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : DirichletCharacter.IsPrimitive χ) :
    ReflectsConjugateZeros (DirichletCharacter.LFunction χ) := by
  rintro ρ ⟨hz, hpos, hlt⟩
  have hcomp : DirichletCharacter.completedLFunction χ ρ = 0 :=
    (completedLFunction_eq_zero_iff χ hpos).mpr hz
  have hbarpos : 0 < (starRingEnd ℂ ρ).re := by simpa using hpos
  have hbarlt : (starRingEnd ℂ ρ).re < 1 := by simpa using hlt
  have hne : ρ ≠ 1 := by
    intro heq
    rw [heq] at hlt
    norm_num at hlt
  have hcompbar : DirichletCharacter.completedLFunction χ⁻¹ (starRingEnd ℂ ρ) = 0 := by
    apply (completedLFunction_eq_zero_iff χ⁻¹ hbarpos).mpr
    calc
      DirichletCharacter.LFunction χ⁻¹ (starRingEnd ℂ ρ) =
          starRingEnd ℂ (DirichletCharacter.LFunction χ ρ) :=
        (dirichlet_LFunction_conj χ hne).symm
      _ = 0 := by rw [hz]; exact map_zero _
  have hfe := DirichletCharacter.IsPrimitive.completedLFunction_one_sub hprim (starRingEnd ℂ ρ)
  rw [hcompbar, mul_zero] at hfe
  have htargetPos : 0 < (1 - starRingEnd ℂ ρ).re := by
    rw [real_one_sub]
    simpa using hbarlt
  refine ⟨(completedLFunction_eq_zero_iff χ htargetPos).mp hfe, htargetPos, ?_⟩
  rw [real_one_sub]
  simpa using hbarpos
