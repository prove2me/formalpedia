-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.rationalActionSuffices
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:11:30.506106+00:00
-- url     : https://prove2.me/submissions/3002dad1-162f-41a6-92e2-b3b462bdc9de

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter Set
open scoped ENNReal Topology
noncomputable section

theorem solution (H : ℝ → ℝ≥0∞) (hH : Monotone H) (x cap : ℝ) (hc : 0 ≤ cap) :
    (⨆ (d : ℝ) (_ : 0 ≤ d ∧ d ≤ cap), ENNReal.ofReal d + H (x-d)) =
    ⨆ (a : ℚ) (_ : 0 ≤ (a:ℝ) ∧ (a:ℝ) ≤ cap), ENNReal.ofReal (a:ℝ) + H (x-a) := by
  let V := ⨆ (a : ℚ) (_ : 0 ≤ (a:ℝ) ∧ (a:ℝ) ≤ cap), ENNReal.ofReal (a:ℝ) + H (x-a)
  apply le_antisymm
  · apply iSup_le
    intro d
    apply iSup_le
    intro hd
    change ENNReal.ofReal d+H (x-d) ≤ V
    rcases hd.1.eq_or_lt with hzero | hpos
    · have h0 : d=0 := hzero.symm
      subst d
      exact le_iSup_of_le (0:ℚ) (le_iSup_of_le
        (show 0 ≤ ((0:ℚ):ℝ) ∧ ((0:ℚ):ℝ) ≤ cap by simpa using hc) (by simp))
    · let e (n : ℕ) := 1 / ((n:ℝ)+1)
      have e0 (n : ℕ) : 0 < e n := by unfold e; positivity
      have hh (n : ℕ) : max 0 (d-e n) < d :=
        (max_lt_iff).2 ⟨hpos,sub_lt_self _ (e0 n)⟩
      choose a ha using (fun n => exists_rat_btwn (hh n))
      have hA0 (n : ℕ) : 0 ≤ (a n:ℝ) := (le_max_left 0 (d-e n)).trans (ha n).1.le
      have hAc (n : ℕ) : (a n:ℝ) ≤ cap := (ha n).2.le.trans hd.2
      have hlim : Tendsto (fun n => (a n:ℝ)) atTop (𝓝 d) := by
        have hE : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hLo : Tendsto (fun n => d-e n) atTop (𝓝 d) := by
          simpa only [sub_zero] using tendsto_const_nhds.sub hE
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hLo tendsto_const_nhds
          (fun n => (le_max_right 0 (d-e n)).trans (ha n).1.le) (fun n => (ha n).2.le)
      have hL : Tendsto (fun n => ENNReal.ofReal (a n:ℝ) + H (x-d)) atTop
          (𝓝 (ENNReal.ofReal d+H (x-d))) :=
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim).add tendsto_const_nhds
      apply le_of_tendsto hL
      exact Eventually.of_forall (fun n => calc
        _ ≤ ENNReal.ofReal (a n:ℝ)+H (x-a n) :=
          add_le_add_right (hH (by linarith [(ha n).2])) _
        _ ≤ V := le_iSup_of_le (a n) (le_iSup_of_le ⟨hA0 n,hAc n⟩ le_rfl))
  · apply iSup_le
    intro a
    apply iSup_le
    intro ha
    exact le_iSup_of_le (a:ℝ) (le_iSup_of_le ha le_rfl)
