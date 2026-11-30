-- Prove2me | solution 1 for NullCone.WeightedSwap.wang_unequal_weight_cutoff_limits
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T22:57:54.197001+00:00
-- url     : https://prove2.me/submissions/c58d7ebc-ea47-4888-a629-9d8baf04216f

import Theorems.hex_96.hex_95.Thm_NullCone_WeightedSwap_signed_amplitude_eq_overlap
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset Filter Topology NullCone.WeightedSwap
open scoped BigOperators

private theorem prefix_is_cycles {r : ℕ} (hr : 0 < r) (n : ℕ) (i : ℕ ⊕ ℕ) :
    i ∈ prefixCut (r * n) n ↔ cycleIndex r i < n := by
  cases i with
  | inl j =>
    simp only [prefixCut, inl_mem_disjSum, mem_range, cycleIndex, Sum.elim_inl]
    rw [Nat.div_lt_iff_lt_mul hr, Nat.mul_comm]
  | inr j => simp [prefixCut, cycleIndex]

private theorem eventually_in_prefix {r : ℕ} (hr : 1 ≤ r) (i : ℕ ⊕ ℕ) :
    ∀ᶠ n : ℕ in atTop, i ∈ prefixCut (r * n) n := by
  filter_upwards [eventually_ge_atTop (cycleIndex r i + 1)] with n hn
  exact (prefix_is_cycles (by omega) n i).2 (by omega)

private theorem prefix_tendsto {r : ℕ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ => prefixCut (r * n) n) atTop atTop := by
  refine tendsto_atTop.2 (fun s => ?_)
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ => empty_subset _
  | insert i s _ ih =>
    filter_upwards [eventually_in_prefix hr i, ih] with n hi hs
    exact insert_subset_iff.mpr ⟨hi, hs⟩

private theorem amplitude_on_prefix (w₀ w₁ : ℝ) (z : ℂ) (h₀ : 0 < w₀) (h₁ : 0 < w₁)
    {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    signedAmplitude w₀ w₁ z (range (r * n)) (range n) =
      (referenceResponse w₀ w₁ z * ((2 - (r : ℝ)) * w₀ + w₁) / 2) * (n : ℝ) := by
  have hn : n ≤ r * n := by simpa using Nat.mul_le_mul_right n hr
  have hcut := inter_eq_right.mpr (range_mono hn)
  rw [(signed_amplitude_eq_overlap w₀ w₁ z (range (r * n)) (range n) h₀ h₁).2, hcut]
  simp only [card_range, Nat.cast_mul]
  ring

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis (ℕ ⊕ ℕ) ℂ H) (w₀ w₁ : ℝ) (z : ℂ) (r : ℕ)
    (h₀ : 0 < w₀) (h₁ : 0 < w₁) (hγ : z.re < 1) (hr : 1 ≤ r)
    (hratio : 2 + w₁ / w₀ < (r : ℝ)) :
    (∀ q : ℕ, 1 ≤ q → ∀ n : ℕ, ∀ i : ℕ ⊕ ℕ,
      i ∈ prefixCut (q * n) n ↔ cycleIndex q i < n) ∧
    (∀ q : ℕ, 1 ≤ q → Monotone (fun n : ℕ => prefixCut (q * n) n)) ∧
    (∀ q : ℕ, 1 ≤ q → ∀ x : H,
      Tendsto (fun n : ℕ => ∑ i ∈ prefixCut (q * n) n, b.repr x i • b i)
        atTop (𝓝 x)) ∧
    (∀ q : ℕ, 1 ≤ q → ∀ n : ℕ,
      signedAmplitude w₀ w₁ z (range (q * n)) (range n) =
        (referenceResponse w₀ w₁ z * ((2 - (q : ℝ)) * w₀ + w₁) / 2) * (n : ℝ)) ∧
    Tendsto (fun n : ℕ => signedAmplitude w₀ w₁ z (range n) (range n)) atTop atTop ∧
    Tendsto (fun n : ℕ => signedAmplitude w₀ w₁ z (range (r * n)) (range n)) atTop atBot := by
  have hresponse : 0 < referenceResponse w₀ w₁ z := by
    rw [(signed_amplitude_eq_overlap w₀ w₁ z (range 1) (range 1) h₀ h₁).1]
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.2 h₀))
      (Real.sqrt_pos.2 h₁)) (sub_pos.2 hγ)) (add_pos h₀ h₁)
  refine ⟨fun q hq => prefix_is_cycles (by omega), ?_, ?_,
    fun q hq => amplitude_on_prefix w₀ w₁ z h₀ h₁ hq, ?_, ?_⟩
  · intro q _ n m h
    exact disjSum_mono (range_mono (Nat.mul_le_mul_left q h)) (range_mono h)
  · intro q hq x
    exact (b.hasSum_repr x).comp (prefix_tendsto hq)
  · have hp : 0 < referenceResponse w₀ w₁ z * ((2 - (1 : ℕ) : ℝ) * w₀ + w₁) / 2 := by
      simpa only [Nat.cast_one, show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using
        (div_pos (mul_pos hresponse (add_pos h₀ h₁)) (by norm_num : (0 : ℝ) < 2))
    have hcase (n : ℕ) : signedAmplitude w₀ w₁ z (range n) (range n) =
        (referenceResponse w₀ w₁ z * ((2 - (1 : ℕ) : ℝ) * w₀ + w₁) / 2) * (n : ℝ) := by
      simpa only [one_mul] using amplitude_on_prefix w₀ w₁ z h₀ h₁ (r := 1) (by omega) n
    simp only [hcase]
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hp
  · have hdiv : w₁ / w₀ < (r : ℝ) - 2 := by linarith only [hratio]
    have hf : (2 - (r : ℝ)) * w₀ + w₁ < 0 := by
      nlinarith only [(div_lt_iff₀ h₀).mp hdiv]
    have hn := div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hresponse hf) (by norm_num : (0 : ℝ) < 2)
    simpa only [amplitude_on_prefix w₀ w₁ z h₀ h₁ hr] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg hn
