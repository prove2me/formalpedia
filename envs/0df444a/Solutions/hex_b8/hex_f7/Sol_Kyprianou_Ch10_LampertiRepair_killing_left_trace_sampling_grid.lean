-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.killing_left_trace_sampling_grid
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:48:41.081525+00:00
-- url     : https://prove2.me/submissions/efdb5b73-bd4a-4451-b6ce-c1da041a42de

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution :
    let k (n : ℕ) (s : ℝ≥0) : ℕ := ⌊(s : ℝ) * ((n : ℝ) + 1)⌋₊ - 1
    let d (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) / ((n : ℝ≥0) + 1)
    (∀ n, Measurable (k n)) ∧ ∀ s : ℝ≥0, 0 < s →
      (∀ n, d n (k n s) < s) ∧ Tendsto (fun n => d n (k n s)) atTop (𝓝[<] s) := by
  let k (n : ℕ) (s : ℝ≥0) : ℕ := ⌊(s : ℝ) * ((n : ℝ) + 1)⌋₊ - 1
  let d (n j : ℕ) : ℝ≥0 := (j : ℝ≥0) / ((n : ℝ≥0) + 1)
  refine ⟨?_,?_⟩
  · intro n
    exact (measurable_of_countable (fun j : ℕ => j-1)).comp
      (Nat.measurable_floor.comp (NNReal.continuous_coe.measurable.mul_const _))
  intro s hs
  have hsR : 0 < (s : ℝ) := NNReal.coe_pos.mpr hs
  have hGrid (n : ℕ) :
      (d n (k n s) : ℝ) < (s : ℝ) ∧ (s : ℝ) < (d n (k n s) : ℝ) + 2 / ((n : ℝ) + 1) := by
    let N := (n : ℝ) + 1
    let j := ⌊(s : ℝ) * N⌋₊
    have hN : 0 < N := by dsimp [N]; positivity
    have hSN : 0 < (s : ℝ)*N := mul_pos hsR hN
    have hFloor : (j : ℝ) ≤ (s : ℝ)*N := Nat.floor_le hSN.le
    have hUp : (s : ℝ)*N < (j : ℝ)+1 := Nat.lt_floor_add_one _
    change (↑(d n (k n s)) : ℝ) < _ ∧ _ < _
    simp only [d,NNReal.coe_div,NNReal.coe_add,NNReal.coe_one,NNReal.coe_natCast]
    change ((j-1 : ℕ) : ℝ)/N < (s : ℝ) ∧ (s : ℝ) < ((j-1 : ℕ) : ℝ)/N + 2/N
    rw [div_lt_iff₀ hN, ← add_div, lt_div_iff₀ hN]
    by_cases hj : 1 ≤ j
    · rw [Nat.cast_sub hj,Nat.cast_one]
      constructor <;> linarith
    · have hJ : j = 0 := Nat.eq_zero_of_not_pos hj
      rw [hJ] at hUp ⊢
      norm_num at hUp ⊢
      constructor <;> linarith
  have hlt (n : ℕ) : d n (k n s) < s := NNReal.coe_lt_coe.mp (hGrid n).1
  refine ⟨hlt,tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall hlt⟩⟩
  apply NNReal.tendsto_coe.mp
  apply tendsto_order.mpr
  refine ⟨?_,fun a ha => Eventually.of_forall fun n => (hGrid n).1.trans ha⟩
  intro a ha
  have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) / ((n : ℝ)+1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using h0
  filter_upwards [h2.eventually (gt_mem_nhds (sub_pos.mpr ha))] with n hn
  have h := (hGrid n).2
  linarith

