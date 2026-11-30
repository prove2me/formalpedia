-- Prove2me | solution 1 for ListReplicableBias.LowerBound.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T20:42:54.259082+00:00
-- url     : https://prove2.me/submissions/165df130-d775-45ab-9abf-72b144cd53f2

import Mathlib
import Definitions.hex_a7.hex_69.Def_ListReplicableBias_LowerBound_ListReplicability

noncomputable section

open MeasureTheory
open scoped ENNReal

open ListReplicableBias.LowerBound

theorem solution (p q : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    (∑ x : Bool, bernMass q x ^ 2 / bernMass p x) =
      1 + (p - q) ^ 2 / (p * (1 - p)) ∧
    (p ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) →
      (∑ x : Bool, bernMass q x ^ 2 / bernMass p x) ≤
        Real.exp ((16 / 3 : ℝ) * (p - q) ^ 2)) := by
  obtain ⟨hp0, hp1⟩ := hp
  have h1p : (1 - p) ≠ 0 := by linarith
  have hp0' : p ≠ 0 := by linarith
  have hid : (∑ x : Bool, bernMass q x ^ 2 / bernMass p x) =
      1 + (p - q) ^ 2 / (p * (1 - p)) := by
    simp only [Fintype.univ_bool, Finset.mem_singleton, Bool.true_eq_false, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, bernMass, if_true, Bool.false_eq_true, if_false]
    field_simp
    ring
  refine ⟨hid, fun hpI => ?_⟩
  rw [hid]
  obtain ⟨a, b⟩ := hpI
  have hpp : 0 < p * (1 - p) := by nlinarith
  have hk : (p - q) ^ 2 / (p * (1 - p)) ≤ (16 / 3) * (p - q) ^ 2 := by
    rw [div_le_iff₀ hpp]
    have : 3 / 16 ≤ p * (1 - p) := by nlinarith
    nlinarith [sq_nonneg (p - q)]
  have := Real.add_one_le_exp ((16 / 3 : ℝ) * (p - q) ^ 2)
  linarith
