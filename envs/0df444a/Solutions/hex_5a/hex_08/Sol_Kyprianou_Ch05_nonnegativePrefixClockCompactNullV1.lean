-- Prove2me | solution 1 for Kyprianou.Ch05.nonnegativePrefixClockCompactNullV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T19:59:43.22426+00:00
-- url     : https://prove2.me/submissions/733109bd-d0a1-4444-b512-90f124e4480b

import Mathlib
import Theorems.hex_cd.hex_2c.Thm_Kyprianou_Ch05_nonnegativeRestrictedTsumMonotoneV1
import Theorems.hex_c9.hex_c1.Thm_Kyprianou_Ch05_nonnegativePrefixGapLengthV1
import Theorems.hex_69.hex_39.Thm_Kyprianou_Ch05_disjointGapComplementNullV1
open MeasureTheory ProbabilityTheory Filter Set Function Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Compact null complement of the skipped variation-clock gaps. -/
theorem solution
    {ι : Type} [LinearOrder ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) :
    ∃ K : Set ℝ, IsCompact K ∧ volume K = 0 ∧
      ∀ t : ι, (∑' i, (Iic t).indicator w i) ∈ K := by
  classical
  let A (i : ι) := ∑' j, (Iio i).indicator w j
  let B (i : ι) := ∑' j, (Iic i).indicator w j
  let L := ∑' j, w j
  let J := Function.support w
  letI : Countable J := hs.countable_support.to_subtype
  let U := ⋃ i : J, Ioo (A i) (B i)
  have hA0 (i : ι) : 0 ≤ A i := by
    apply tsum_nonneg
    intro j
    by_cases hj : j ∈ Iio i <;> simp [hj, hw j]
  have hB0 (i : ι) : 0 ≤ B i := by
    apply tsum_nonneg
    intro j
    by_cases hj : j ∈ Iic i <;> simp [hj, hw j]
  have hBL (i : ι) : B i ≤ L := by
    simpa [B, L] using
      Kyprianou.Ch05.nonnegativeRestrictedTsumMonotoneV1 w hw hs
        (Iic i) univ (subset_univ _)
  have hsep (i k : ι) (hik : i < k) : B i ≤ A k :=
    Kyprianou.Ch05.nonnegativeRestrictedTsumMonotoneV1 w hw hs
      (Iic i) (Iio k) (fun j hj => lt_of_le_of_lt hj hik)
  have hmono (i k : ι) (hik : i ≤ k) : B i ≤ B k :=
    Kyprianou.Ch05.nonnegativeRestrictedTsumMonotoneV1 w hw hs
      (Iic i) (Iic k) (fun j hj => le_trans hj hik)
  have hd : Pairwise (Function.onFun Disjoint (fun i : J => Ioo (A i) (B i))) := by
    intro i k hik
    change Disjoint (Ioo (A i) (B i)) (Ioo (A k) (B k))
    have hne : (i : ι) ≠ (k : ι) := fun he => hik (Subtype.ext he)
    rw [Set.disjoint_left]
    intro z hz hz'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (not_lt_of_ge (hz.2.le.trans (hsep i k hlt))) hz'.1
    · exact (not_lt_of_ge (hz'.2.le.trans (hsep k i hgt))) hz.1
  have hsub (i : J) : Ioo (A i) (B i) ⊆ Icc 0 L :=
    fun z hz => ⟨(hA0 i).trans hz.1.le, hz.2.le.trans (hBL i)⟩
  have hlen (i : J) : B i - A i = w i :=
    Kyprianou.Ch05.nonnegativePrefixGapLengthV1 w hw hs i
  have ht : (∑' i : J, ENNReal.ofReal (B i - A i)) = ENNReal.ofReal L := by
    simp_rw [hlen]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i : J => hw i) (hs.subtype _)]
    rw [tsum_subtype_eq_of_support_subset (show w.support ⊆ J from Subset.rfl)]
  refine ⟨Icc 0 L \ U, isCompact_Icc.diff (isOpen_iUnion fun _ => isOpen_Ioo), ?_, ?_⟩
  · exact Kyprianou.Ch05.disjointGapComplementNullV1
      (fun i : J => A i) (fun i : J => B i) L hd hsub ht
  · intro t
    refine ⟨⟨hB0 t, hBL t⟩, ?_⟩
    intro hz
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    by_cases hti : t < (i : ι)
    · exact (not_lt_of_ge (hsep t i hti)) hi.1
    · exact (not_lt_of_ge (hmono i t (le_of_not_gt hti))) hi.2

