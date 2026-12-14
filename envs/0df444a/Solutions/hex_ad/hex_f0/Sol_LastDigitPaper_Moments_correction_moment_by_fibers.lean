-- Prove2me | solution 1 for LastDigitPaper.Moments.correction_moment_by_fibers
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T19:28:11.791925+00:00
-- url     : https://prove2.me/submissions/8acc79bb-45b8-44dc-af05-0fce5f53fb77

import Mathlib
import Definitions.hex_4d.hex_53.Def_Paper_ContourDefs_Defs
import Definitions.hex_8e.hex_f2.Def_Paper_Moments_Defs
import Theorems.hex_f8.hex_86.Thm_LastDigitPaper_Moments_auxOrder_eq_correction_fiber_card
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



























lemma analyticAt_one_sub_cpow_neg {p : ℕ} (hp : 0 < p) (s : ℂ) :
    AnalyticAt ℂ (fun y : ℂ => 1 - (p : ℂ) ^ (-y)) s := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  exact ((differentiable_id.neg.const_cpow (.inl hp0)).const_sub 1).analyticAt s



lemma analyticAt_factor {q : ℕ × ℤ} (hp : IsSievePrime q.1) (s : ℂ) :
    AnalyticAt ℂ (factor q) s := by
  have hp' : 0 < q.1 := by simp only [IsSievePrime] at hp; omega
  exact analyticAt_one_sub_cpow_neg hp' s





lemma factor_order_zero_of_ne_lattice {p : ℕ} (hp : IsSievePrime p) {k : ℤ} {s : ℂ}
    (hs : factor (p, k) s ≠ 0) : analyticOrderNatAt (factor (p, k)) s = 0 := by
  have ha := analyticAt_factor (q := (p, k)) hp s
  have hne : factor (p, k) s ≠ 0 := hs
  have hzero : analyticOrderAt (factor (p, k)) s = 0 := ha.analyticOrderAt_eq_zero.mpr hne
  simp [analyticOrderNatAt, hzero]

























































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



lemma zero_list_mem_open {Z : Finset ℂ} {z w : ℂ}
    (hZ : ∀ ρ, ρ ∈ Z ↔ ρ ∈ OpenRectangle z w ∧ riemannZeta ρ = 0 ∧ ρ ≠ 1)
    {x : ℂ} (hx : x ∈ Z) : x ∈ OpenRectangle z w ∧ riemannZeta x = 0 ∧ x ≠ 1 :=
  (hZ x).mp hx





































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

lemma solution {K : Finset (ℕ × ℤ)} {Z : Finset ℂ} {z w : ℂ}
    (hK : ∀ p k, (p, k) ∈ K ↔ IsSievePrime p ∧ correctionPoint p k ∈ OpenRectangle z w)
    (hZ : ∀ ρ, ρ ∈ Z ↔ ρ ∈ OpenRectangle z w ∧ riemannZeta ρ = 0 ∧ ρ ≠ 1)
    (j : ℕ) :
    (∑ x ∈ Z ∪ correctionImage K,
        (∑ u ∈ auxiliaryCorrectionIndices K, (analyticOrderNatAt (factor u) x : ℂ)) * x ^ j) =
      ∑ q ∈ K, correctionPoint q.1 q.2 ^ j := by
  classical
  have hK' : ∀ q ∈ K, IsSievePrime q.1 := fun q hq => ((hK q.1 q.2).mp hq).1
  have hzero_out : ∀ x ∈ Z ∪ correctionImage K, x ∉ correctionImage K →
      (∑ u ∈ auxiliaryCorrectionIndices K, (analyticOrderNatAt (factor u) x : ℂ)) * x ^ j = 0 := by
    intro x hx hxnot
    have hzero : ∀ u ∈ auxiliaryCorrectionIndices K, analyticOrderNatAt (factor u) x = 0 := by
      intro u hu
      apply factor_order_zero_of_ne_lattice (auxiliaryCorrectionIndices_sievePrimes K u hu)
      intro hroot
      obtain ⟨l, hl⟩ := (factor_zero_iff (auxiliaryCorrectionIndices_sievePrimes K u hu) u.2 x).mp hroot
      have hp : IsSievePrime u.1 := auxiliaryCorrectionIndices_sievePrimes K u hu
      have hxOpen : x ∈ OpenRectangle z w := by
        cases Finset.mem_union.mp hx with
        | inl hZmem => exact (zero_list_mem_open hZ hZmem).1
        | inr hImem => exact correctionImage_open hK hImem
      have hmem : (u.1, l) ∈ K := (hK u.1 l).mpr ⟨hp, hl.symm ▸ hxOpen⟩
      apply hxnot
      exact hl.symm ▸ Finset.mem_image.mpr ⟨(u.1, l), hmem, rfl⟩
    have hsum : (∑ u ∈ auxiliaryCorrectionIndices K,
        (analyticOrderNatAt (factor u) x : ℂ)) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [hzero u hu, Nat.cast_zero]
    rw [hsum, zero_mul]
  calc
    _ = ∑ x ∈ correctionImage K,
        (∑ u ∈ auxiliaryCorrectionIndices K, (analyticOrderNatAt (factor u) x : ℂ)) * x ^ j := by
      symm
      exact Finset.sum_subset Finset.subset_union_right hzero_out
    _ = ∑ x ∈ correctionImage K, (K.filter (fun q => correctionPoint q.1 q.2 = x)).card * x ^ j := by
      apply Finset.sum_congr rfl
      intro x hx
      have hcard := auxOrder_eq_correction_fiber_card hK hx
      exact_mod_cast congrArg (fun n : ℕ => ((n : ℂ) * x ^ j)) hcard
    _ = ∑ x ∈ correctionImage K,
        ∑ q ∈ K.filter (fun q => correctionPoint q.1 q.2 = x), correctionPoint q.1 q.2 ^ j := by
      apply Finset.sum_congr rfl
      intro x hx
      symm
      calc
        (∑ q ∈ K.filter (fun q => correctionPoint q.1 q.2 = x),
            correctionPoint q.1 q.2 ^ j) =
            ∑ _q ∈ K.filter (fun q => correctionPoint q.1 q.2 = x), x ^ j := by
          apply Finset.sum_congr rfl
          intro q hq
          rw [(Finset.mem_filter.mp hq).2]
        _ = _ := by simp
    _ = ∑ q ∈ K.filter (fun q => correctionPoint q.1 q.2 ∈ correctionImage K),
        correctionPoint q.1 q.2 ^ j :=
      Finset.sum_fiberwise_eq_sum_filter K (correctionImage K)
        (fun q => correctionPoint q.1 q.2) (fun q => correctionPoint q.1 q.2 ^ j)
    _ = _ := by
      have hfilter : K.filter (fun q => correctionPoint q.1 q.2 ∈ correctionImage K) = K := by
        ext q
        simp only [Finset.mem_filter]
        constructor
        · intro hq
          exact hq.1
        · intro hq
          exact ⟨hq, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
      rw [hfilter]
