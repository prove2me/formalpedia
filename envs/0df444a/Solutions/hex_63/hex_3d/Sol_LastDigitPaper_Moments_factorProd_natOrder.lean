-- Prove2me | solution 1 for LastDigitPaper.Moments.factorProd_natOrder
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T18:48:19.556721+00:00
-- url     : https://prove2.me/submissions/a31da98c-3fce-48f0-ada1-b3bd28b74fe3

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_5a.hex_1c.Thm_LastDigitPaper_Moments_analyticAt_factorProd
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



























lemma analyticAt_one_sub_cpow_neg {p : ℕ} (hp : 0 < p) (s : ℂ) :
    AnalyticAt ℂ (fun y : ℂ => 1 - (p : ℂ) ^ (-y)) s := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact ((differentiable_id.neg.const_cpow (.inl hp0)).const_sub 1).analyticAt s



lemma analyticAt_factor {q : ℕ × ℤ} (hp : IsSievePrime q.1) (s : ℂ) :
    AnalyticAt ℂ (factor q) s := by
  have hp' : 0 < q.1 := by simp only [IsSievePrime] at hp; omega
  exact analyticAt_one_sub_cpow_neg hp' s









lemma factorProd_nonzero_at_two {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) : (∏ q ∈ K, factor q (2 : ℂ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro q hq
  rw [factor, Complex.cpow_neg, Complex.cpow_two]
  have hp := hK q hq
  rcases hp with h | h | h <;> simp [h] <;> norm_num





















lemma analyticOrderNatAt_of_ne_zero {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hne : f x ≠ 0) : analyticOrderNatAt f x = 0 := by
  have hz := hf.analyticOrderAt_eq_zero.mpr hne
  simp [analyticOrderNatAt, hz]

lemma no_local_zero_of_entire_nonzero_at_two {f : ℂ → ℂ}
    (hf : ∀ x, AnalyticAt ℂ f x) (hne : f (2 : ℂ) ≠ 0) (x : ℂ) :
    ¬ ∀ᶠ y in 𝓝 x, f y = 0 := by
  intro hzero
  have hfreq : ∃ᶠ y in 𝓝[≠] x, f y = 0 :=
    (hzero.filter_mono nhdsWithin_le_nhds).frequently
  have hglobal : AnalyticOnNhd ℂ f Set.univ := fun y _ => hf y
  have hall := hglobal.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ x) hfreq
  exact hne (hall (Set.mem_univ (2 : ℂ)))

lemma analyticOrder_ne_top_of_entire_nonzero_at_two {f : ℂ → ℂ}
    (hf : ∀ x, AnalyticAt ℂ f x) (hne : f (2 : ℂ) ≠ 0) (x : ℂ) :
    analyticOrderAt f x ≠ ⊤ := by
  intro htop
  apply no_local_zero_of_entire_nonzero_at_two hf hne x
  simpa [analyticOrderAt, hf x] using htop











































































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
    (hK : ∀ q ∈ K, IsSievePrime q.1) (x : ℂ) :
    analyticOrderNatAt (fun s => ∏ q ∈ K, factor q s) x =
      ∑ q ∈ K, analyticOrderNatAt (factor q) x := by
  classical
  induction K using Finset.induction_on with
  | empty =>
      simp [analyticOrderNatAt_of_ne_zero (analyticAt_const (x := x))]
  | @insert q K hq ih =>
      have hK' : ∀ r ∈ K, IsSievePrime r.1 := fun r hr => hK r (Finset.mem_insert_of_mem hr)
      have heq : (fun s => ∏ r ∈ insert q K, factor r s) =
          (factor q) * (fun s => ∏ r ∈ K, factor r s) := by
        funext s
        simp [Finset.prod_insert, hq]
      rw [heq, Finset.sum_insert hq]
      rw [analyticOrderNatAt_mul (analyticAt_factor (hK q (by simp)) x)
          (analyticAt_factorProd hK' x)
          (analyticOrder_ne_top_of_entire_nonzero_at_two (analyticAt_factor (hK q (by simp))) (by
            rw [factor, Complex.cpow_neg, Complex.cpow_two]
            have hp := hK q (by simp)
            rcases hp with h | h | h <;> simp [h] <;> norm_num) x)
          (by
            apply analyticOrder_ne_top_of_entire_nonzero_at_two (analyticAt_factorProd hK')
            exact factorProd_nonzero_at_two hK')]
      exact congrArg (fun t => analyticOrderNatAt (factor q) x + t) (ih hK')
