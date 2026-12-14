-- Prove2me | solution 1 for LastDigitPaper.Moments.auxiliary_natOrder_of_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:14:10.819379+00:00
-- url     : https://prove2.me/submissions/3277cd6d-9cf7-4e16-8c7b-d9ae26ad592e

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_5a.hex_1c.Thm_LastDigitPaper_Moments_analyticAt_factorProd
import Theorems.hex_63.hex_3d.Thm_LastDigitPaper_Moments_factorProd_natOrder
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









































lemma factorProd_nonzero_at_two {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) : (∏ q ∈ K, factor q (2 : ℂ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro q hq
  rw [factor, Complex.cpow_neg, Complex.cpow_two]
  have hp := hK q hq
  rcases hp with h | h | h <;> simp [h] <;> norm_num

lemma auxiliary_nonzero_at_two {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) : auxiliary K (2 : ℂ) ≠ 0 := by
  have hz := riemannZeta_ne_zero_of_one_le_re (s := (2 : ℂ)) (by norm_num)
  have hz1 : riemannZeta₁ (2 : ℂ) ≠ 0 := by
    rw [riemannZeta_eq_inv_sub_mul (s := (2 : ℂ)) (by norm_num)] at hz
    intro hzero
    have hfinal := hz
    rw [hzero, mul_zero] at hfinal
    exact hfinal rfl
  exact mul_ne_zero hz1 (factorProd_nonzero_at_two hK)

lemma analyticAt_auxiliary {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) (s : ℂ) :
    AnalyticAt ℂ (auxiliary K) s :=
  (differentiable_riemannZeta₁.analyticAt s).mul (analyticAt_factorProd hK s)

lemma auxiliary_no_local_zero {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) (s : ℂ) :
    ¬ ∀ᶠ y in 𝓝 s, auxiliary K y = 0 := by
  intro hzero
  have hfreq : ∃ᶠ y in 𝓝[≠] s, auxiliary K y = 0 :=
    (hzero.filter_mono nhdsWithin_le_nhds).frequently
  have hglobal : AnalyticOnNhd ℂ (auxiliary K) Set.univ := fun x _ => analyticAt_auxiliary hK x
  have hall := hglobal.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_univ (Set.mem_univ s) hfreq
  exact auxiliary_nonzero_at_two hK (hall (Set.mem_univ (2 : ℂ)))

lemma auxiliary_order_ne_top {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) (s : ℂ) :
    analyticOrderAt (auxiliary K) s ≠ ⊤ := by
  intro htop
  apply auxiliary_no_local_zero hK s
  simpa [analyticOrderAt, analyticAt_auxiliary hK s] using htop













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

lemma auxiliary_eq_zeta_mul {K : Finset (ℕ × ℤ)} {s : ℂ} (hs : s ≠ 1) :
    auxiliary K s = (s - 1) * riemannZeta s * ∏ q ∈ K, factor q s := by
  unfold auxiliary
  rw [riemannZeta_eq_inv_sub_mul hs]
  have hs0 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  calc
    riemannZeta₁ s * (∏ q ∈ K, factor q s) =
        ((s - 1) * (s - 1)⁻¹) * riemannZeta₁ s * ∏ q ∈ K, factor q s := by
      rw [mul_inv_cancel₀ hs0, one_mul]
    _ = _ := by ring









































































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
    (hK : ∀ q ∈ K, IsSievePrime q.1) {x : ℂ} (hx : x ≠ 1) :
    analyticOrderNatAt (auxiliary K) x = analyticOrderNatAt riemannZeta x +
      ∑ q ∈ K, analyticOrderNatAt (factor q) x := by
  have hEq : auxiliary K =ᶠ[𝓝 x]
      fun s => (s - 1) * riemannZeta s * ∏ q ∈ K, factor q s := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with s hs
    exact auxiliary_eq_zeta_mul hs
  have hOrder := analyticOrderAt_congr hEq
  change (analyticOrderAt (auxiliary K) x).toNat = _
  rw [hOrder]
  have hz : AnalyticAt ℂ riemannZeta x :=
    differentiableOn_riemannZeta.analyticAt (isOpen_compl_singleton.mem_nhds hx)
  have hline : AnalyticAt ℂ (fun s : ℂ => s - 1) x := by fun_prop
  have hleft : AnalyticAt ℂ ((fun s : ℂ => s - 1) * riemannZeta) x := hline.mul hz
  have hright := analyticAt_factorProd hK x
  have hnleft : analyticOrderAt ((fun s : ℂ => s - 1) * riemannZeta) x ≠ ⊤ := by
    intro ht
    apply auxiliary_order_ne_top hK x
    rw [hOrder]
    exact analyticOrderAt_mul_eq_top_of_left ht
  have hnline : analyticOrderAt (fun s : ℂ => s - 1) x ≠ ⊤ := by
    apply analyticOrder_ne_top_of_entire_nonzero_at_two (f := fun s : ℂ => s - 1)
    · intro y
      fun_prop
    · norm_num
  have hnzeta : analyticOrderAt riemannZeta x ≠ ⊤ := by
    intro ht
    apply auxiliary_order_ne_top hK x
    rw [hOrder]
    exact analyticOrderAt_mul_eq_top_of_left (analyticOrderAt_mul_eq_top_of_right ht)
  have hnright := analyticOrder_ne_top_of_entire_nonzero_at_two
    (analyticAt_factorProd hK) (factorProd_nonzero_at_two hK) x
  calc
    (analyticOrderAt (fun s => (s - 1) * riemannZeta s * ∏ q ∈ K, factor q s) x).toNat =
        analyticOrderNatAt (((fun s : ℂ => s - 1) * riemannZeta) *
          (fun s => ∏ q ∈ K, factor q s)) x := rfl
    _ = analyticOrderNatAt ((fun s : ℂ => s - 1) * riemannZeta) x +
        analyticOrderNatAt (fun s => ∏ q ∈ K, factor q s) x := by
      rw [analyticOrderNatAt_mul hleft hright hnleft hnright]
    _ = analyticOrderNatAt riemannZeta x +
        analyticOrderNatAt (fun s => ∏ q ∈ K, factor q s) x := by
      congr 1
      rw [analyticOrderNatAt_mul hline hz hnline hnzeta,
        analyticOrderNatAt_of_ne_zero hline (sub_ne_zero.mpr hx), zero_add]
    _ = _ := by rw [factorProd_natOrder hK]
