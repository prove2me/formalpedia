-- Prove2me | solution 1 for StaticProphetSec.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-12-01T05:04:17.713399+00:00
-- url     : https://prove2.me/submissions/08311383-2c9b-4bfb-a116-6fcc01b5e240

import Mathlib
import Definitions.hex_e5.hex_fc.Def_StaticProphetSec_gamma
import Definitions.hex_7b.hex_a6.Def_StaticProphetSec_UT
import Definitions.hex_43.hex_82.Def_StaticProphetSec_AR
import Definitions.hex_b2.hex_ea.Def_StaticProphetSec_poisE

open scoped NNReal Nat

namespace Sol_SPS_lemma_7

open StaticProphetSec

noncomputable def p (lam : ℝ≥0) (j : ℕ) : ℝ := Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ j / (j ! : ℝ)

lemma p_eq (lam : ℝ≥0) (j : ℕ) :
    (ProbabilityTheory.poissonMeasure lam).real {j} = p lam j :=
  ProbabilityTheory.poissonMeasure_real_singleton lam j

lemma p_nonneg (lam : ℝ≥0) (j : ℕ) : 0 ≤ p lam j := by
  unfold p; positivity

lemma hasSum_p (lam : ℝ≥0) : HasSum (p lam) 1 :=
  ProbabilityTheory.hasSum_one_poissonMeasure lam

lemma summable_p (lam : ℝ≥0) : Summable (p lam) := (hasSum_p lam).summable

lemma p_succ (lam : ℝ≥0) (j : ℕ) :
    ((j : ℝ) + 1) * p lam (j + 1) = (lam : ℝ) * p lam j := by
  unfold p
  rw [Nat.factorial_succ]
  push_cast
  have h1 : (j ! : ℝ) ≠ 0 := by positivity
  have h2 : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

lemma summable_fp (lam : ℝ≥0) (f : ℕ → ℝ) (h0 : ∀ j, 0 ≤ f j) (h1 : ∀ j, f j ≤ 1) :
    Summable (fun j => f j * p lam j) :=
  Summable.of_nonneg_of_le (fun j => mul_nonneg (h0 j) (p_nonneg lam j))
    (fun j => by
      have := p_nonneg lam j
      nlinarith [h1 j]) (summable_p lam)

lemma poisE_eq (f : ℕ → ℝ) (lam : ℝ≥0) : poisE f lam = ∑' j, f j * p lam j := by
  unfold poisE; simp_rw [p_eq]

/-- Splitting a summable series. -/
lemma split (g : ℕ → ℝ) (hg : Summable g) (n : ℕ) :
    ∑' j, g j = ∑ j ∈ Finset.range n, g j + ∑' i, g (i + n) :=
  (hg.sum_add_tsum_nat_add n).symm

lemma finite_id (lam : ℝ≥0) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (j : ℝ) * p lam j = (lam : ℝ) * ∑ j ∈ Finset.range n, p lam j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, mul_add]
    have := p_succ lam n
    push_cast
    linarith

/-- `P(X < k)` -/
lemma lt_eq (k : ℕ) (lam : ℝ≥0) :
    poisE (fun j => if j < k then 1 else 0) lam = ∑ j ∈ Finset.range k, p lam j := by
  rw [poisE_eq, split _ (summable_fp lam _ (fun j => by split_ifs <;> norm_num)
    (fun j => by split_ifs <;> norm_num)) k]
  have : ∀ i, (if i + k < k then (1:ℝ) else 0) * p lam (i + k) = 0 := by
    intro i; rw [if_neg (by omega)]; ring
  simp only [this, tsum_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [if_pos (Finset.mem_range.mp hj)]; ring

/-- `P(X > k)` -/
lemma gt_eq (k : ℕ) (lam : ℝ≥0) :
    poisE (fun j => if k < j then 1 else 0) lam = ∑' i, p lam (i + (k + 1)) := by
  rw [poisE_eq, split _ (summable_fp lam _ (fun j => by split_ifs <;> norm_num)
    (fun j => by split_ifs <;> norm_num)) (k + 1)]
  have h1 : ∑ j ∈ Finset.range (k + 1), (if k < j then (1:ℝ) else 0) * p lam j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [if_neg (by have := Finset.mem_range.mp hj; omega)]; ring
  rw [h1, zero_add]
  congr 1; ext i
  rw [if_pos (by omega)]; ring

lemma UT_nonneg (k j : ℕ) : 0 ≤ UT k j := by
  unfold UT; apply le_min zero_le_one; positivity

lemma UT_le (k j : ℕ) : UT k j ≤ 1 := by unfold UT; exact min_le_left _ _

lemma AR_nonneg (k j : ℕ) : 0 ≤ AR k j := by
  unfold AR; apply le_min zero_le_one; positivity

lemma AR_le (k j : ℕ) : AR k j ≤ 1 := by unfold AR; exact min_le_left _ _

lemma UT_eq (k : ℕ) (hk : 1 ≤ k) (lam : ℝ≥0) :
    (k : ℝ) * poisE (UT k) lam =
      (lam : ℝ) * ∑ j ∈ Finset.range k, p lam j + (k : ℝ) * ∑' i, p lam (i + (k + 1)) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  rw [poisE_eq, split _ (summable_fp lam _ (UT_nonneg k) (UT_le k)) (k + 1), mul_add,
    Finset.mul_sum, ← finite_id lam k]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' : (j : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have : UT k j = (j : ℝ) / k := by
      unfold UT; apply min_eq_right; rw [div_le_one hkpos]; exact hj'
    rw [this]; field_simp
  · rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr; intro i
    have : UT k (i + (k + 1)) = 1 := by
      unfold UT; apply min_eq_left; rw [one_le_div hkpos]; push_cast; linarith
    rw [this]; ring

lemma AR_eq (k : ℕ) (hk : 1 ≤ k) (lam : ℝ≥0) :
    (lam : ℝ) * poisE (AR k) lam =
      (lam : ℝ) * ∑ j ∈ Finset.range k, p lam j + (k : ℝ) * ∑' i, p lam (i + (k + 1)) := by
  rw [poisE_eq, split _ (summable_fp lam _ (AR_nonneg k) (AR_le k)) k, mul_add]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ k := by
      have := Finset.mem_range.mp hj; exact_mod_cast (show j + 1 ≤ k by omega)
    have : AR k j = 1 := by
      unfold AR; apply min_eq_left; rw [one_le_div (by positivity)]; exact hj'
    rw [this, one_mul]
  · rw [← tsum_mul_left, ← tsum_mul_left]
    apply tsum_congr; intro i
    have hpos : (0 : ℝ) < ((i + k : ℕ) : ℝ) + 1 := by positivity
    have hle : (k : ℝ) ≤ ((i + k : ℕ) : ℝ) + 1 := by push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have : AR k (i + k) = (k : ℝ) / (((i + k : ℕ) : ℝ) + 1) := by
      unfold AR; apply min_eq_right; rw [div_le_one hpos]; exact hle
    rw [this]
    have hs := p_succ lam (i + k)
    rw [show i + k + 1 = i + (k + 1) by omega] at hs
    rw [← mul_assoc, mul_comm (lam : ℝ), mul_assoc, ← hs]
    field_simp

end Sol_SPS_lemma_7

open Sol_SPS_lemma_7 in
theorem solution (k : ℕ) (hk : 1 ≤ k) :
    (∀ lam : ℝ≥0,
      (k : ℝ) * StaticProphetSec.poisE (StaticProphetSec.UT k) lam =
          (lam : ℝ) * StaticProphetSec.poisE (fun j => if j < k then 1 else 0) lam
            + (k : ℝ) * StaticProphetSec.poisE (fun j => if k < j then 1 else 0) lam ∧
      (lam : ℝ) * StaticProphetSec.poisE (fun j => if j < k then 1 else 0) lam
          + (k : ℝ) * StaticProphetSec.poisE (fun j => if k < j then 1 else 0) lam =
        (lam : ℝ) * StaticProphetSec.poisE (StaticProphetSec.AR k) lam) ∧
    StaticProphetSec.poisE (StaticProphetSec.UT k) (k : ℝ≥0) = StaticProphetSec.gamma k ∧
    StaticProphetSec.poisE (StaticProphetSec.AR k) (k : ℝ≥0) = StaticProphetSec.gamma k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  -- total mass: S + p_k + T = 1
  have htot : ∀ lam : ℝ≥0, ∑ j ∈ Finset.range k, p lam j + p lam k
      + ∑' i, p lam (i + (k + 1)) = 1 := by
    intro lam
    rw [← (hasSum_p lam).tsum_eq, split _ (summable_p lam) (k + 1), Finset.sum_range_succ]
  have hpk : p (k : ℝ≥0) k = 1 - StaticProphetSec.gamma k := by
    unfold p StaticProphetSec.gamma; push_cast; ring
  refine ⟨fun lam => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [UT_eq k hk, lt_eq, gt_eq]
  · rw [AR_eq k hk, lt_eq, gt_eq]
  · have h := UT_eq k hk (k : ℝ≥0)
    have ht := htot (k : ℝ≥0)
    push_cast at h ht
    apply mul_left_cancel₀ hkpos.ne'
    have e : ∑ j ∈ Finset.range k, p (k : ℝ≥0) j + ∑' i, p (k : ℝ≥0) (i + (k + 1))
        = StaticProphetSec.gamma k := by linarith
    rw [h, ← e]; ring
  · have h := AR_eq k hk (k : ℝ≥0)
    have ht := htot (k : ℝ≥0)
    push_cast at h ht
    apply mul_left_cancel₀ hkpos.ne'
    have e : ∑ j ∈ Finset.range k, p (k : ℝ≥0) j + ∑' i, p (k : ℝ≥0) (i + (k + 1))
        = StaticProphetSec.gamma k := by linarith
    rw [h, ← e]; ring
