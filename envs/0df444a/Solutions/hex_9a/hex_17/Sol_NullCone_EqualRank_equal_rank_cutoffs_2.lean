-- Prove2me | solution 2 for NullCone.EqualRank.equal_rank_cutoffs
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T06:19:30.424077+00:00
-- url     : https://prove2.me/submissions/5c7e46f1-076e-46be-af36-306cf2cf8ad0

import Definitions.hex_1a.hex_cf.Def_NullConeEqualRankModel
import Theorems.hex_c4.hex_cb.Thm_NullCone_WeightedSwap_shin09_equal_rank_cutoff_limits

/- Proofs from SHIN09 pull request 1, commit 7b9a10536258715ca3032a1eabc710600aca3c2a. -/

namespace NullCone.EqualRank

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section

private theorem block_eq (z : ℂ) (a b : Prop) [Decidable a] [Decidable b] :
    block z a b = (1 - z.re) * (4 * bit (a ∧ b) - bit a - bit b) := by
  by_cases ha : a <;> by_cases hb : b <;>
    simp [block, flipForm, bit, ha, hb, Complex.add_re]
  all_goals ring

variable {ι : Type*} [DecidableEq ι]

private theorem sum_bit {s t : Finset ι} (h : t ⊆ s) :
    (∑ j ∈ s, bit (j ∈ t)) = (t.card : ℝ) := by
  simp [bit, Finset.inter_eq_right.mpr h]

/-- The intersection counts the labels on which both members of a swap survive. -/
theorem twiceAmplitude_eq (w : ℝ) (z : ℂ) (a b : Finset ι) :
    twiceAmplitude w z a b =
      w * (1 - z.re) * (4 * ((a ∩ b).card : ℝ) - a.card - b.card) := by
  have hab : a ∩ b ⊆ a ∪ b := Finset.Subset.trans inter_subset_left subset_union_left
  calc
    _ = w * ∑ j ∈ a ∪ b, (1 - z.re) *
        (4 * bit (j ∈ a ∩ b) - bit (j ∈ a) - bit (j ∈ b)) := by
          simp only [twiceAmplitude, block_eq, mem_inter]
    _ = _ := by
      simp only [← mul_sum, sum_sub_distrib, sum_bit hab, sum_bit subset_union_left,
        sum_bit subset_union_right]
      ring

private def toWeighted : Route → NullCone.WeightedSwap.RankRoute
  | .aligned => .aligned
  | .positive => .positive
  | .zero => .zero
  | .negative => .negative
  | .opposed => .opposed

private theorem first_eq : firstBand = NullCone.WeightedSwap.firstBand := rfl

private theorem second_eq (r : Route) :
    secondBand r = NullCone.WeightedSwap.secondBand (toWeighted r) := by
  cases r <;> rfl

private theorem value_eq (r : Route) (k : ℕ) :
    value r k = NullCone.WeightedSwap.rankValue (toWeighted r) k := by
  cases r <;> rfl

private theorem twice_unit (a b : Finset ι) :
    twiceAmplitude 1 0 a b = 2 * NullCone.WeightedSwap.signedAmplitude 1 1 0 a b := by
  have response : NullCone.WeightedSwap.referenceResponse 1 1 0 = 1 := by
    norm_num [NullCone.WeightedSwap.referenceResponse, NullCone.WeightedSwap.swapChange,
      NullCone.WeightedSwap.swapForm]
  rw [twiceAmplitude, one_mul, NullCone.WeightedSwap.signedAmplitude, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases ha : j ∈ a <;> by_cases hb : j ∈ b <;>
    norm_num [ha, hb, block, bit, flipForm, response, NullCone.WeightedSwap.signedBlock,
      NullCone.WeightedSwap.swapChange, NullCone.WeightedSwap.swapForm]

end
end NullCone.EqualRank

open NullCone.EqualRank
universe u

theorem solution :
    (∀ {ι : Type u} [DecidableEq ι] (w : ℝ) (z : ℂ) (a b : Finset ι),
      twiceAmplitude w z a b =
        w * (1 - z.re) * (4 * ((a ∩ b).card : ℝ) - a.card - b.card)) ∧
    (∀ (r : Route) (k : ℕ),
      (firstBand k).card = 6 * (k + 1) ∧ (secondBand r k).card = 6 * (k + 1)) ∧
    (∀ r : Route, Monotone firstBand ∧ Monotone (secondBand r) ∧
      ∀ i, ∃ k, i ∈ firstBand k ∧ i ∈ secondBand r k) ∧
    (∀ (w : ℝ) (z : ℂ) (r : Route) (k : ℕ),
      twiceAmplitude w z (firstBand k) (secondBand r k) =
        2 * w * (1 - z.re) * (value r k : ℝ)) := by
  obtain ⟨ranks, exhaustions, values, _⟩ :=
    NullCone.WeightedSwap.shin09_equal_rank_cutoff_limits 1 0 (by norm_num) (by norm_num)
  refine ⟨fun w z a b => twiceAmplitude_eq w z a b, ?_, ?_, ?_⟩
  · intro r k
    simpa only [first_eq, second_eq] using ranks (toWeighted r) k
  · intro r
    simpa only [first_eq, second_eq] using exhaustions (toWeighted r)
  · intro w z r k
    have hunit : twiceAmplitude 1 0 (firstBand k) (secondBand r k) = 2 * (value r k : ℝ) := by
      rw [twice_unit, first_eq, second_eq, values, value_eq]
      norm_num
    rw [twiceAmplitude_eq] at hunit
    norm_num at hunit
    rw [twiceAmplitude_eq, hunit]
    ring
