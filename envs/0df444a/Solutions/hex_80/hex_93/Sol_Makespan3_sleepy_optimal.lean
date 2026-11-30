-- Prove2me | solution 1 for Makespan3.sleepy_optimal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-29T18:13:06.168134+00:00
-- url     : https://prove2.me/submissions/b79f6c83-bac2-4ebc-b536-8752cd920007
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_99.hex_97.Def_Makespan3
import Theorems.hex_5f.hex_58.Thm_Makespan3_sleepy_upper
import Theorems.hex_bf.hex_b8.Thm_Makespan3_sleepy_forced
import Theorems.hex_9d.hex_e2.Thm_Makespan3_adaptive_two_job
import Theorems.hex_a3.hex_9d.Thm_Makespan3_adaptive_three_equal
import Theorems.hex_91.hex_94.Thm_Makespan3_adaptive_six_job
import Theorems.hex_fe.hex_2e.Thm_Makespan3_adaptive_eight_job
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open Makespan3

namespace Makespan3.SleepyProof

theorem w_bounds {w : ℝ} (hw : RootW w) : 8037/10000 < w ∧ w < 8038/10000 := by
  unfold RootW at hw
  constructor
  · by_contra h; push Not at h
    nlinarith [sq_nonneg (w - 8037/10000), sq_nonneg w]
  · by_contra h; push Not at h
    nlinarith [sq_nonneg (w - 8038/10000), sq_nonneg w]

theorem root_exists : ∃ w : ℝ, RootW w := by
  have hc : ContinuousOn (fun w : ℝ => 2*w^3 - w^2 + 2*w - 2) (Set.Icc 0 1) := by
    fun_prop
  have := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hc
  obtain ⟨w, -, hw⟩ := this (show (0:ℝ) ∈ Set.Icc (2*0^3 - 0^2 + 2*0 - 2) (2*1^3 - 1^2 + 2*1 - 2)
    by norm_num)
  exact ⟨w, hw⟩

theorem root_unique {a b : ℝ} (ha : RootW a) (hb : RootW b) : a = b := by
  unfold RootW at ha hb
  have e : (a - b) * (2*(a^2 + a*b + b^2) - (a + b) + 2) = 0 := by linear_combination ha - hb
  have hpos : 0 < 2*(a^2 + a*b + b^2) - (a + b) + 2 := by
    nlinarith [sq_nonneg (a + b - 1/3), sq_nonneg (a - b)]
  rcases mul_eq_zero.1 e with h | h
  · linarith
  · linarith

theorem inner_pos {w m : ℝ} (hw1 : 8037/10000 < w) (hw2 : w < 8038/10000) (hm0 : 0 ≤ m)
    (hm : m ≤ 201/1000) :
    0 < 2*w^4 + 3*w^3 - w^2 - 1 - m * (2*w^3 + 2*w^2 - w + 2) := by
  have hb : 0 < 2*w^3 + 2*w^2 - w + 2 := by nlinarith
  have h1 : m * (2*w^3 + 2*w^2 - w + 2) ≤ 201/1000 * (2*w^3 + 2*w^2 - w + 2) :=
    mul_le_mul_of_nonneg_right hm hb.le
  have hw0 : 0 < w := by linarith
  have e2 : (8037/10000)^2 < w^2 := by nlinarith
  have e3 : (8037/10000)^3 < w^3 := by nlinarith
  have e4 : (8037/10000)^4 < w^4 := by nlinarith
  have f2 : w^2 < (8038/10000)^2 := by nlinarith
  have f3 : w^3 < (8038/10000)^3 := by nlinarith
  nlinarith

/-- The eight-job value strictly exceeds `H` above the critical fraction. -/
theorem phi_strict (w : ℝ) (hw : RootW w) (m : ℝ) (hm1 : 1 - w < m) (hm2 : m ≤ 201/1000) :
    1 + w/(1+w) < 3/2 + m + (2*w - 1) / (2*w*(w*(1+w)) - m*(1+w)/(1-m)) *
      (1 - m - w*(1+w) + (1/2 - w) * (m*(1+w)/(1-m))) := by
  obtain ⟨hw1, hw2⟩ := w_bounds hw
  have hcub : 2*w^3 - w^2 + 2*w - 2 = 0 := hw
  have hm0 : 0 ≤ m := by linarith
  have h1m : 0 < 1 - m := by linarith
  have h1w : 0 < 1 + w := by linarith
  obtain ⟨N, hN⟩ : ∃ N, N = 2*w*(w*(1+w))*(1-m) - m*(1+w) := ⟨_, rfl⟩
  have hNpos : 0 < N := by
    rw [hN]
    have : 2*w*(w*(1+w)) > 2 := by nlinarith
    nlinarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 - m - w*(1+w))*(1-m) + (1/2 - w)*m*(1+w) := ⟨_, rfl⟩
  have hden : 2*w*(w*(1+w)) - m*(1+w)/(1-m) = N / (1 - m) := by
    rw [hN]; field_simp
  have hbr : 1 - m - w*(1+w) + (1/2 - w) * (m*(1+w)/(1-m)) = Q / (1 - m) := by
    rw [hQ]; field_simp
  rw [hden, hbr]
  have hterm : (2*w - 1) / (N / (1 - m)) * (Q / (1 - m)) = (2*w - 1) * Q / N := by
    field_simp
  rw [hterm]
  obtain ⟨L, hL⟩ : ∃ L, L = (w + 1) * (2*w^4 + 3*w^3 - w^2 - 1 - m * (2*w^3 + 2*w^2 - w + 2)) :=
    ⟨_, rfl⟩
  have hG : ((1/2 + m)*(1+w) - w) * N + (2*w - 1)*(1+w)*Q = (m - (1 - w)) * L := by
    rw [hN, hQ, hL]
    linear_combination (-w^3 - 2*w^2 + 1) * hcub
  have hLpos : 0 < L := by
    rw [hL]; exact mul_pos (by linarith) (inner_pos hw1 hw2 hm0 hm2)
  have hGpos : 0 < ((1/2 + m)*(1+w) - w) * N + (2*w - 1)*(1+w)*Q := by
    rw [hG]; exact mul_pos (by linarith) hLpos
  have hdiff : 3/2 + m + (2*w - 1) * Q / N - (1 + w/(1+w)) =
      (((1/2 + m)*(1+w) - w) * N + (2*w - 1)*(1+w)*Q) / ((1 + w) * N) := by
    field_simp; ring
  have : 0 < (((1/2 + m)*(1+w) - w) * N + (2*w - 1)*(1+w)*Q) / ((1 + w) * N) :=
    div_pos hGpos (by positivity)
  linarith

/-- A static fraction with strict ratio `H` must be the critical one. -/
theorem unique_fraction (w : ℝ) (hw : RootW w) (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hS : StrictBound (sleepy α) (1 + w/(1+w))) : α = 1 - w := by
  obtain ⟨hw1, hw2⟩ := w_bounds hw
  set β : ℕ → ℝ → ℝ := fun _ _ => α with hβdef
  have hβ : ∀ k p, 0 < p → 0 ≤ β k p ∧ β k p ≤ 1 := fun _ _ _ => ⟨h0, h1⟩
  have hS' : StrictBound (adaptive β) (1 + w/(1+w)) := hS
  have h1w : 0 < 1 + w := by linarith
  have hH : w/(1+w) < 44562/100000 := by
    rw [div_lt_iff₀ h1w]; linarith
  -- two jobs: α ≥ 1 - w
  have h2 : 1 + (1 - α)/(2 - α) ≤ 1 + w/(1+w) := Makespan3.adaptive_two_job β hβ _ hS' 0 1 one_pos
  have hlo : 1 - w ≤ α := by
    have h2a : 0 < 2 - α := by linarith
    have : (1 - α)/(2 - α) ≤ w/(1+w) := by linarith
    rw [div_le_div_iff₀ h2a h1w] at this
    nlinarith
  -- three equal jobs: α ≤ 0.2229
  have h3 : 1 + α + α ≤ 1 + w/(1+w) := Makespan3.adaptive_three_equal β hβ _ hS' 0 1 one_pos
  -- six jobs: α < 0.2
  have h6 : 1 + 62500/203401 + α * (1 - 62500/203401) ≤
      (1 + w/(1+w)) * (1 + max 0 (α * (1 + 62500/203401) - 62500/203401)) :=
    Makespan3.adaptive_six_job β hβ _ hS' α (by linarith) 0
      (fun _ _ _ _ _ => ⟨by linarith, le_rfl⟩) 1 one_pos
  rw [max_eq_left (by linarith)] at h6
  have hhi : α ≤ 201/1000 := by linarith
  -- eight jobs, then the strict eight-job value
  have h8 := Makespan3.adaptive_eight_job w hw β hβ _ hS' α hlo hhi 0
    (fun _ _ _ _ _ => hlo) (fun _ _ _ _ _ => le_rfl) 1 one_pos
  by_contra hne
  have hgt : 1 - w < α := lt_of_le_of_ne hlo (Ne.symm hne)
  have := phi_strict w hw α hgt hhi
  linarith

end Makespan3.SleepyProof

open Makespan3.SleepyProof in
theorem solution : Makespan3.SleepyOptimal := by
  refine ⟨?_, fun w hw => ?_⟩
  · obtain ⟨w, hw⟩ := root_exists
    exact ⟨w, hw, fun v hv => root_unique hv hw⟩
  obtain ⟨hw1, hw2⟩ := w_bounds hw
  have h1w : 0 < 1 + w := by linarith
  refine ⟨?_, fun α h0 h1 => Makespan3.sleepy_forced w hw α h0 h1,
    ⟨Makespan3.sleepy_upper w hw, Makespan3.sleepy_forced w hw (1 - w) (by linarith) (by linarith)⟩,
    fun α h0 h1 hS => unique_fraction w hw α h0 h1 hS⟩
  have hcub : 2*w^3 - w^2 + 2*w - 2 = 0 := hw
  have e : 1 + w/(1+w) = (1 + 2*w)/(1+w) := by field_simp; ring
  rw [e, div_pow, div_pow]
  field_simp
  linear_combination hcub
