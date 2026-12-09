-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4CappedRecoveryWeightLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:51:02.208967+00:00
-- url     : https://prove2.me/submissions/e596fb28-728d-47e9-ab3d-14584f37e923

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Finite recovery horizons exhaust the exact weighted recovery mass
including the possibility of never recovering. -/
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T : Ω → ℝ≥0∞) (hT : Measurable T) (w : Ω → ℝ≥0∞) (hw : Measurable w) :
    (⨆ n : ℕ, ∫⁻ ω, if T ω ≤ (n:ℝ≥0∞) then w ω else 0 ∂P) =
      ∫⁻ ω, if T ω < ⊤ then w ω else 0 ∂P := by
  let f (n : ℕ) (ω : Ω) := if T ω ≤ (n:ℝ≥0∞) then w ω else 0
  have hf (n : ℕ) : Measurable (f n) := Measurable.ite
    (measurableSet_le hT measurable_const) hw measurable_const
  have hM : Monotone f := by
    intro n m hnm ω
    by_cases h : T ω ≤ (n:ℝ≥0∞)
    · have h' : T ω ≤ (m:ℝ≥0∞) := h.trans (by exact_mod_cast hnm)
      rw [show f n ω = w ω from if_pos h,show f m ω = w ω from if_pos h']
    · rw [show f n ω = 0 from if_neg h]
      exact zero_le
  have H (ω : Ω) : (⨆ n, f n ω) = if T ω < ⊤ then w ω else 0 := by
    by_cases h : T ω < ⊤
    · obtain ⟨n,hn⟩ := exists_nat_ge (T ω).toNNReal
      have h' : T ω ≤ (n:ℝ≥0∞) := by
        rw [←ENNReal.coe_toNNReal h.ne]
        exact_mod_cast hn
      rw [if_pos h]
      apply le_antisymm (iSup_le (fun n => by unfold f; split <;> simp))
      exact le_iSup_of_le n (by rw [show f n ω = w ω from if_pos h'])
    · have h' (n : ℕ) : ¬T ω ≤ (n:ℝ≥0∞) :=
        fun hn => h (hn.trans_lt (ENNReal.natCast_lt_top n))
      simp [f,h,h']
  change (⨆ n, ∫⁻ ω, f n ω ∂P) = _
  rw [←lintegral_iSup hf hM]
  exact lintegral_congr H
