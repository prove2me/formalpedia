-- Prove2me | solution 1 for LastDigitPaper.Moments.finiteD40_eq_auxiliary
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:52:10.261034+00:00
-- url     : https://prove2.me/submissions/f688e131-fda6-4141-9166-44b2e38804fe

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_5a.hex_1c.Thm_LastDigitPaper_Moments_analyticAt_factorProd
import Theorems.hex_36.hex_67.Thm_LastDigitPaper_Moments_logDeriv_zeta_one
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


















lemma logDeriv_factor {p : ℕ} (hp : 0 < p) (k : ℤ) (hp' : IsSievePrime p) {s : ℂ}
    (hfactor : factor (p, k) s ≠ 0) :
    logDeriv (factor (p, k)) s = (Real.log p : ℂ) / ((p : ℂ) ^ s - 1) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hpow : (p : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hp0)
  have hden : (p : ℂ) ^ s - 1 ≠ 0 := by
    intro h
    apply hfactor
    rw [sub_eq_zero] at h
    simp [factor, Complex.cpow_neg, h]
  rw [logDeriv_apply, deriv_factor hp k s, log_natCast_sievePrime hp']
  simp only [factor, Complex.cpow_neg]
  field_simp [hfactor, hpow, hden]

lemma logDeriv_auxiliary {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) {s : ℂ}
    (hzeta1 : riemannZeta₁ s ≠ 0) (hfac : ∀ q ∈ K, factor q s ≠ 0) :
    logDeriv (auxiliary K) s =
      logDeriv riemannZeta₁ s + ∑ q ∈ K, logDeriv (factor q) s := by
  unfold auxiliary
  change logDeriv (fun y => riemannZeta₁ y * ∏ q ∈ K, factor q y) s = _
  have hprod : (∏ q ∈ K, factor q s) ≠ 0 := Finset.prod_ne_zero_iff.mpr hfac
  rw [logDeriv_mul s hzeta1 hprod (differentiable_riemannZeta₁ s)
    (analyticAt_factorProd hK s).differentiableAt]
  exact congrArg (fun t => logDeriv riemannZeta₁ s + t)
    (logDeriv_prod hfac (fun q hq => (analyticAt_factor (hK q hq) s).differentiableAt))
























































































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

lemma solution {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) {s : ℂ} (hs : s ≠ 1)
    (hzeta1 : riemannZeta₁ s ≠ 0) (hfac : ∀ q ∈ K, factor q s ≠ 0) :
    finiteD40 K s = -logDeriv (auxiliary K) s + (s - 1)⁻¹ := by
  rw [logDeriv_auxiliary hK hzeta1 hfac, LastDigitPaper.Moments.logDeriv_zeta_one hs hzeta1]
  have hlocal : ∀ q ∈ K, logDeriv (factor q) s = (Real.log q.1 : ℂ) / ((q.1 : ℂ) ^ s - 1) := by
    intro q hq
    have hp : 0 < q.1 := by
      have hs := hK q hq
      simp only [IsSievePrime] at hs
      omega
    exact logDeriv_factor hp q.2 (hK q hq) (hfac q hq)
  rw [Finset.sum_congr rfl hlocal]
  unfold finiteD40
  rw [logDeriv_apply]
  ring
