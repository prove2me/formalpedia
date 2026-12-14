-- Prove2me | solution 1 for LastDigitPaper.Moments.factor_order_at_lattice
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:49:03.703583+00:00
-- url     : https://prove2.me/submissions/7836d3cd-730c-4754-9db0-c0e331874f17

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













lemma log_natCast_sievePrime {p : ℕ} (_hp : IsSievePrime p) :
    Complex.log (p : ℂ) = (Real.log p : ℂ) := by
  have hp0 : 0 ≤ (p : ℝ) := by positivity
  have heq := Complex.ofReal_log (x := (p : ℝ)) hp0
  rw [Complex.ofReal_natCast] at heq
  exact heq.symm

lemma log_sievePrime_ne_zero {p : ℕ} (hp : IsSievePrime p) : (Real.log p : ℂ) ≠ 0 := by
  have hp1 : (1 : ℝ) < p := by
    have hp1 : 1 < p := by simp only [IsSievePrime] at hp; omega
    exact_mod_cast hp1
  exact_mod_cast (Real.log_pos hp1).ne'









lemma factor_zero_at_lattice {p : ℕ} (hp : IsSievePrime p) (k : ℤ) :
    factor (p, k) (correctionPoint p k) = 0 :=
  (factor_zero_iff hp k _).mpr ⟨k, rfl⟩

lemma analyticAt_one_sub_cpow_neg {p : ℕ} (hp : 0 < p) (s : ℂ) :
    AnalyticAt ℂ (fun y : ℂ => 1 - (p : ℂ) ^ (-y)) s := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact ((differentiable_id.neg.const_cpow (.inl hp0)).const_sub 1).analyticAt s



lemma analyticAt_factor {q : ℕ × ℤ} (hp : IsSievePrime q.1) (s : ℂ) :
    AnalyticAt ℂ (factor q) s := by
  have hp' : 0 < q.1 := by simp only [IsSievePrime] at hp; omega
  exact analyticAt_one_sub_cpow_neg hp' s

lemma deriv_factor {p : ℕ} (hp : 0 < p) (k : ℤ) (s : ℂ) :
    deriv (factor (p, k)) s = (p : ℂ) ^ (-s) * Complex.log (p : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hd : HasDerivAt (fun y : ℂ => (p : ℂ) ^ (-y))
      ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)) s :=
    ((hasStrictDerivAt_id s).neg.const_cpow (.inl hp0)).hasDerivAt
  have heq : deriv (fun y : ℂ => 1 - (p : ℂ) ^ (-y)) s =
      -((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)) :=
    (hd.const_sub 1).deriv
  change deriv (fun y : ℂ => 1 - (p : ℂ) ^ (-y)) s = _
  rw [heq]
  ring













































































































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

lemma solution {p : ℕ} (hp : IsSievePrime p) (k : ℤ) :
    analyticOrderNatAt (factor (p, k)) (correctionPoint p k) = 1 := by
  have hp' : 0 < p := by simp only [IsSievePrime] at hp; omega
  have ha := analyticAt_factor (q := (p, k)) hp (correctionPoint p k)
  have ha0 := ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (factor_zero_at_lattice hp k)
  have hderiv : deriv (factor (p, k)) (correctionPoint p k) ≠ 0 := by
    rw [deriv_factor hp' k (correctionPoint p k)]
    apply mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by
      have : 0 < p := hp'
      exact_mod_cast this.ne')))
    rw [log_natCast_sievePrime hp]
    exact log_sievePrime_ne_zero hp
  have horder : analyticOrderAt (factor (p, k)) (correctionPoint p k) = 1 :=
    ha0 hderiv
  simp [analyticOrderNatAt, horder]
