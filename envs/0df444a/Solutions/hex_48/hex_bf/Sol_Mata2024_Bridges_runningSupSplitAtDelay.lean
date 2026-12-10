-- Prove2me | solution 1 for Mata2024.Bridges.runningSupSplitAtDelay
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:59:53.445413+00:00
-- url     : https://prove2.me/submissions/5f094bc7-f77c-4c8a-80d4-74220129311c

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Theorems.hex_0f.hex_96.Thm_Noba2021_Bridges_cadlagTimeShift
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (p : ℝ≥0→ℝ) (hp : IsCadlag p) (s t : ℝ≥0) :
    let q (u : ℝ≥0) := p (s+u)-p s
    let S := LevyExtrema.SBA.runSup
    S p (s+t)=max (S p s) (p s+S q t) := by
  dsimp only
  let q (u : ℝ≥0) := p (s+u)-p s
  let S := LevyExtrema.SBA.runSup
  have hc : IsCadlag q := (Noba2021.Bridges.cadlagTimeShift p hp s).1
  have hB (f : ℝ≥0→ℝ) (hf : IsCadlag f) (T : ℝ≥0) : BddAbove (f '' Icc 0 T) := by
    obtain ⟨B,hB,h⟩ := Noba2021.Bridges.cadlagCompactBound f hf T
    exact ⟨B,by rintro _ ⟨u,hu,rfl⟩; exact (le_abs_self _).trans (h u hu.2)⟩
  have hN (f : ℝ≥0→ℝ) (T : ℝ≥0) : (f '' Icc 0 T).Nonempty :=
    ⟨f 0,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩
  have hLe {T u : ℝ≥0} (hu : u≤T) : p u≤S p T :=
    le_csSup (hB p hp T) ⟨u,⟨bot_le,hu⟩,rfl⟩
  have h1 : S p s ≤ S p (s+t) := by
    apply csSup_le (hN p s)
    rintro u ⟨v,hv,rfl⟩
    exact hLe (hv.2.trans (le_add_of_nonneg_right bot_le))
  have h2 : p s+S q t ≤ S p (s+t) := by
    rw [add_comm (p s), ← le_sub_iff_add_le]
    apply csSup_le (hN q t)
    rintro u ⟨v,hv,rfl⟩
    exact sub_le_sub_right (hLe (show s+v ≤ s+t from add_le_add le_rfl hv.2)) _
  apply le_antisymm _ (max_le h1 h2)
  apply csSup_le (hN p (s+t))
  rintro u ⟨v,hv,rfl⟩
  rcases le_or_gt v s with h|h
  · exact (hLe h).trans (le_max_left _ _)
  · let w := v-s
    have hw : w≤t := tsub_le_iff_right.mpr (by simpa only [add_comm t s] using hv.2)
    have he : s+w=v := by dsimp [w]; exact add_tsub_cancel_of_le h.le
    have hq : q w≤S q t := le_csSup (hB q hc t) ⟨w,⟨bot_le,hw⟩,rfl⟩
    change p (s+w)-p s≤S q t at hq
    rw [he] at hq
    exact (by linarith : p v ≤ p s+S q t).trans (le_max_right _ _)
