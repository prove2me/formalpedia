-- Prove2me | solution 1 for NullCone.EqualRank.equal_rank_cutoffs
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T22:25:45.519166+00:00
-- url     : https://prove2.me/submissions/14113849-4057-47c8-ade6-a10d996a604b

import Definitions.hex_1a.hex_cf.Def_NullConeEqualRankModel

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

private theorem striped_inter (e o f p : ℕ) :
    striped e o ∩ striped f p = striped (min e f) (min o p) := by
  ext i
  cases i <;> simp [striped]

theorem same_rank (r : Route) (k : ℕ) :
    (firstBand k).card = 6 * (k + 1) ∧ (secondBand r k).card = 6 * (k + 1) := by
  cases r <;> simp only [firstBand, secondBand, evenCount, striped, card_disjSum, card_range] <;> omega

/-- In each band cuts grow by inclusion and eventually contain each index. -/
theorem exhaustions (r : Route) :
    Monotone firstBand ∧ Monotone (secondBand r) ∧
    ∀ i, ∃ k, i ∈ firstBand k ∧ i ∈ secondBand r k := by
  refine ⟨?_, ?_, ?_⟩
  · intro k l h
    apply disjSum_mono <;> apply range_mono <;> omega
  · intro k l h
    apply disjSum_mono <;> apply range_mono <;> cases r <;> simp only [evenCount] <;> omega
  · rintro (i | i) <;> refine ⟨i, ?_⟩ <;> cases r <;>
      simp only [firstBand, secondBand, evenCount, striped, inl_mem_disjSum, inr_mem_disjSum,
        mem_range] <;> omega

theorem five_values (w : ℝ) (z : ℂ) (r : Route) (k : ℕ) :
    twiceAmplitude w z (firstBand k) (secondBand r k) =
      2 * w * (1 - z.re) * (value r k : ℝ) := by
  have hr := same_rank r k
  have hc : 4 * (((firstBand k ∩ secondBand r k).card : ℕ) : ℤ) -
      (firstBand k).card - (secondBand r k).card = 2 * value r k := by
    rw [hr.1, hr.2]
    simp only [firstBand, secondBand, striped_inter]
    cases r <;> simp only [evenCount, striped, card_disjSum, card_range, value] <;> omega
  have hreal : 4 * ((firstBand k ∩ secondBand r k).card : ℝ) -
      (firstBand k).card - (secondBand r k).card = 2 * (value r k : ℝ) := by
    exact_mod_cast hc
  rw [twiceAmplitude_eq, hreal]
  ring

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
  refine ⟨?_, same_rank, exhaustions, five_values⟩
  intro ι inst w z a b
  exact twiceAmplitude_eq w z a b
