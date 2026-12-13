-- Prove2me | solution 1 for RefractedLevy2010.Bridges.upperClockConvergesAtStableBarrier
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:42:00.222538+00:00
-- url     : https://prove2.me/submissions/f42caea9-6cba-4053-af40-f36924e4e998

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_3f.hex_25.Thm_RefractedLevy2010_Bridges_approxUpperClockSandwich

open Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ)
    (V : ℕ → ℝ≥0 → Ω → ℝ) (ω : Ω) (a : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ j, 0 < ε j)
    (hStrong : ∀ (K : ℝ≥0) (e : ℝ), 0 < e →
      ∀ᶠ n in atTop, ∀ t ≤ K, |V n t ω-U t ω| ≤ e)
    (hInner : Tendsto (fun j => upper U (a-ε j) ω) atTop
      (𝓝 (upper U a ω)))
    (hOuter : Tendsto (fun j => upper U (a+ε j) ω) atTop
      (𝓝 (upper U a ω))) :
    Tendsto (fun n => upper (V n) a ω) atTop
      (𝓝 (upper U a ω)) := by
  let C := upper U a ω
  let Cn (n : ℕ) := upper (V n) a ω
  let I (j : ℕ) := upper U (a-ε j) ω
  let O (j : ℕ) := upper U (a+ε j) ω
  apply tendsto_order.mpr
  constructor
  · intro m hm
    have hm' : m < ⊤ := hm.trans_le le_top
    let K := m.toNNReal + 1
    have hK : m < (K : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hm'.ne,ENNReal.coe_lt_coe]
      exact lt_add_of_pos_right _ zero_lt_one
    obtain ⟨j,hj⟩ := ((tendsto_order.mp hInner).1 m hm).exists
    filter_upwards [hStrong K (ε j) (hε j)] with n hn
    have hS := (Bridges.approxUpperClockSandwich U (V n) ω K a (ε j) hn).1
    exact (lt_min hj hK).trans_le (hS.trans (min_le_left _ _))
  · intro m hm
    obtain ⟨d,hd₁,hd₂⟩ := exists_between hm
    have hd : d < ⊤ := hd₂.trans_le le_top
    let K := d.toNNReal + 1
    have hK : d < (K : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hd.ne,ENNReal.coe_lt_coe]
      exact lt_add_of_pos_right _ zero_lt_one
    obtain ⟨j,hj⟩ := ((tendsto_order.mp hOuter).2 d hd₁).exists
    filter_upwards [hStrong K (ε j) (hε j)] with n hn
    have hS := (Bridges.approxUpperClockSandwich U (V n) ω K a (ε j) hn).2
    have hDn : min (Cn n) (K : ℝ≥0∞) < d := hS.trans_lt ((min_le_left _ _).trans_lt hj)
    exact ((min_lt_iff.mp hDn).resolve_right hK.not_gt).trans hd₂
