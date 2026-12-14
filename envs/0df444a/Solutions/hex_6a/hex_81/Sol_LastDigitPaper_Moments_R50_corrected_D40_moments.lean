-- Prove2me | solution 1 for LastDigitPaper.Moments.R50_corrected_D40_moments
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:44:30.518873+00:00
-- url     : https://prove2.me/submissions/cb489c0e-91c6-4828-b448-ab672b99427e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_6f.hex_78.Thm_LastDigitPaper_Contour_external_rectangle_residue_simple
import Theorems.hex_5a.hex_1c.Thm_LastDigitPaper_Moments_analyticAt_factorProd
import Theorems.hex_ef.hex_c0.Thm_LastDigitPaper_Moments_analytic_weighted_continuation
import Theorems.hex_d7.hex_28.Thm_LastDigitPaper_Moments_factor_zero_iff
import Theorems.hex_42.hex_a1.Thm_LastDigitPaper_Moments_residue_sum_at_zeta_and_corrections
import Theorems.hex_f8.hex_ab.Thm_LastDigitPaper_Moments_residue_weighted_finiteD40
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

























lemma factor_zero_at_lattice {p : ℕ} (hp : IsSievePrime p) (k : ℤ) :
    factor (p, k) (correctionPoint p k) = 0 :=
  (factor_zero_iff hp k _).mpr ⟨k, rfl⟩



















lemma analyticAt_auxiliary {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) (s : ℂ) :
    AnalyticAt ℂ (auxiliary K) s :=
  (differentiable_riemannZeta₁.analyticAt s).mul (analyticAt_factorProd hK s)

















lemma analyticOrderNatAt_of_ne_zero {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hne : f x ≠ 0) : analyticOrderNatAt f x = 0 := by
  have hz := hf.analyticOrderAt_eq_zero.mpr hne
  simp [analyticOrderNatAt, hz]











lemma auxiliary_natOrder_at_one_zero {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) : analyticOrderNatAt (auxiliary K) 1 = 0 := by
  apply analyticOrderNatAt_of_ne_zero (analyticAt_auxiliary hK 1)
  change riemannZeta₁ 1 * (∏ q ∈ K, factor q 1) ≠ 0
  rw [riemannZeta₁_one, one_mul]
  rw [Finset.prod_ne_zero_iff]
  intro q hq
  have hp := hK q hq
  rw [factor, Complex.cpow_neg, Complex.cpow_one]
  rcases hp with h | h | h <;> simp [h] <;> norm_num

lemma correctionPoint_ne_one {p : ℕ} (hp : IsSievePrime p) (k : ℤ) :
    correctionPoint p k ≠ 1 := by
  intro h
  have hf := factor_zero_at_lattice hp k
  rw [h] at hf
  have hnom : factor (p, k) (1 : ℂ) ≠ 0 := by
    rw [factor, Complex.cpow_neg, Complex.cpow_one]
    rcases hp with h | h | h <;> simp [h] <;> norm_num
  exact hnom hf

















lemma auxiliaryCorrectionIndices_sievePrimes (K : Finset (ℕ × ℤ)) :
    ∀ u ∈ auxiliaryCorrectionIndices K, IsSievePrime u.1 := by
  intro u hu
  have he : u = (2, 0) ∨ u = (3, 0) ∨ u = (5, 0) := by
    simpa [auxiliaryCorrectionIndices] using hu
  rcases he with h | h | h <;> subst u <;> decide





lemma correctionImage_open {K : Finset (ℕ × ℤ)} {z w : ℂ}
    (hK : ∀ p k, (p, k) ∈ K ↔ IsSievePrime p ∧ correctionPoint p k ∈ OpenRectangle z w)
    {x : ℂ} (hx : x ∈ correctionImage K) : x ∈ OpenRectangle z w := by
  rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
  exact ((hK q.1 q.2).mp hq).2

lemma correctionImage_ne_one {K : Finset (ℕ × ℤ)}
    (hK : ∀ q ∈ K, IsSievePrime q.1) {x : ℂ} (hx : x ∈ correctionImage K) : x ≠ 1 := by
  rcases Finset.mem_image.mp hx with ⟨q, hq, rfl⟩
  exact correctionPoint_ne_one (hK q hq) q.2

lemma zero_list_mem_open {Z : Finset ℂ} {z w : ℂ}
    (hZ : ∀ ρ, ρ ∈ Z ↔ ρ ∈ OpenRectangle z w ∧ riemannZeta ρ = 0 ∧ ρ ≠ 1)
    {x : ℂ} (hx : x ∈ Z) : x ∈ OpenRectangle z w ∧ riemannZeta x = 0 ∧ x ≠ 1 :=
  (hZ x).mp hx








lemma finiteD40_three_equals_continuation (K : Finset (ℕ × ℤ)) (s : ℂ) :
    finiteD40 (auxiliaryCorrectionIndices K) s = D40Continuation s := by
  simp [finiteD40, auxiliaryCorrectionIndices, D40Continuation]
  ring







lemma residuePoles_mem_open {K Z _K : Finset ℂ} {Kidx : Finset (ℕ × ℤ)} {z w : ℂ}
    (hK : ∀ p k, (p, k) ∈ Kidx ↔ IsSievePrime p ∧ correctionPoint p k ∈ OpenRectangle z w)
    (hZ : ∀ ρ, ρ ∈ Z ↔ ρ ∈ OpenRectangle z w ∧ riemannZeta ρ = 0 ∧ ρ ≠ 1)
    {x : ℂ} (hx : x ∈ residuePoles Z K Kidx z w) : x ∈ OpenRectangle z w := by
  rw [residuePoles, Finset.mem_union] at hx
  rcases hx with hx | hx
  · rcases Finset.mem_union.mp hx with hz | hi
    · exact (zero_list_mem_open hZ hz).1
    · exact correctionImage_open hK hi
  · by_cases h1 : (1 : ℂ) ∈ OpenRectangle z w
    · have hxeq : x = 1 := by simpa [principalPoles, h1] using hx
      simpa [hxeq] using h1
    · simp [principalPoles, h1] at hx

lemma residuePoles_ne_one_of_aux {Z _K : Finset ℂ} {Kidx : Finset (ℕ × ℤ)} {z w : ℂ}
    (hK : ∀ q ∈ Kidx, IsSievePrime q.1)
    (hZ : ∀ ρ, ρ ∈ Z ↔ ρ ∈ OpenRectangle z w ∧ riemannZeta ρ = 0 ∧ ρ ≠ 1)
    {x : ℂ} (hx : x ∈ Z ∪ correctionImage Kidx) : x ≠ 1 := by
  rcases Finset.mem_union.mp hx with hz | hi
  · exact (zero_list_mem_open hZ hz).2.2
  · exact correctionImage_ne_one hK hi












lemma residue_sum_principal {K : Finset (ℕ × ℤ)} {z w : ℂ} (j : ℕ) :
    (∑ x ∈ principalPoles z w,
      (-(analyticOrderNatAt (auxiliary (auxiliaryCorrectionIndices K)) x : ℂ) * x ^ j +
        (if x = 1 then 1 else 0))) = if (1 : ℂ) ∈ OpenRectangle z w then 1 else 0 := by
  classical
  by_cases h1 : (1 : ℂ) ∈ OpenRectangle z w <;> simp [principalPoles, h1,
    auxiliary_natOrder_at_one_zero (auxiliaryCorrectionIndices_sievePrimes K)]

lemma disjoint_aux_principal {K : Finset (ℕ × ℤ)} {Z : Finset ℂ} {z w : ℂ}
    (hK : ∀ q ∈ K, IsSievePrime q.1)
    (hZ : ∀ ρ, ρ ∈ Z ↔ ρ ∈ OpenRectangle z w ∧ riemannZeta ρ = 0 ∧ ρ ≠ 1) :
    Disjoint (Z ∪ correctionImage K) (principalPoles z w) := by
  rw [Finset.disjoint_left]
  intro x hx hxp
  apply residuePoles_ne_one_of_aux (_K := Z) hK hZ hx
  by_cases h1 : (1 : ℂ) ∈ OpenRectangle z w
  · simpa [principalPoles, h1] using hxp
  · simp [principalPoles, h1] at hxp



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


theorem solution {K : Finset (ℕ × ℤ)} {Z : Finset ℂ} {z w : ℂ}
    (hzw : z.re < w.re ∧ z.im < w.im)
    (hK : ∀ p k, (p, k) ∈ K ↔ IsSievePrime p ∧ correctionPoint p k ∈ OpenRectangle z w)
    (hZ : ∀ ρ, ρ ∈ Z ↔ ρ ∈ OpenRectangle z w ∧ riemannZeta ρ = 0 ∧ ρ ≠ 1)
    (hB : ∀ x ∈ RectangleBoundary z w,
      riemannZeta x ≠ 0 ∧ x ≠ 1 ∧ ∀ p k, IsSievePrime p → factor (p, k) x ≠ 0)
    (j : ℕ) :
    moment K z w j = ∑ ρ ∈ Z, (analyticOrderNatAt riemannZeta ρ : ℂ) * ρ ^ j := by
  let Kaux := auxiliaryCorrectionIndices K
  let residue : ℂ → ℂ := fun x =>
    -(analyticOrderNatAt (auxiliary Kaux) x : ℂ) * x ^ j + if x = 1 then 1 else 0
  have hK' : ∀ q ∈ K, IsSievePrime q.1 := fun q hq => ((hK q.1 q.2).mp hq).1
  have haux : ∀ u ∈ Kaux, IsSievePrime u.1 := by
    intro u hu
    exact auxiliaryCorrectionIndices_sievePrimes K u hu
  have hmain := external_rectangle_residue_simple z w (residuePoles Z Z K z w)
    (fun s => s ^ j * D40Continuation s) residue hzw
    (fun x hx => residuePoles_mem_open (_K := Z) hK hZ hx)
    (fun x hx => analytic_weighted_continuation (_K := Z) hK hZ hB hx j)
    (fun x hx => by
      have hr := residue_weighted_finiteD40 haux x j
      change Tendsto (fun s => (s - x) * (s ^ j * D40Continuation s)) (𝓝[≠] x)
        (𝓝 (residue x))
      simpa only [residue, Kaux, finiteD40_three_equals_continuation K] using hr)
  change moment K z w j = _
  rw [residuePoles] at hmain
  rw [Finset.sum_union (disjoint_aux_principal (K := K) hK' hZ),
    residue_sum_at_zeta_and_corrections hK hZ j, residue_sum_principal (K := K) (z := z) (w := w) j] at hmain
  unfold moment
  linear_combination -hmain
