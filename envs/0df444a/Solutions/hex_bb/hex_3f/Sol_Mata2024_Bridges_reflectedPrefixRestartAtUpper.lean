-- Prove2me | solution 1 for Mata2024.Bridges.reflectedPrefixRestartAtUpper
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:14.86609+00:00
-- url     : https://prove2.me/submissions/516179d5-f108-47c0-9b24-18aee0822f90

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f8.hex_df.Thm_Noba2021_Bridges_bandExitClassification
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Theorems.hex_eb.hex_41.Thm_Noba2021_Bridges_runningSupRestartAtRecord
import Mathlib
open MeasureTheory ProbabilityTheory Filter Set Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (X : ℝ≥0→ℝ) (hX : IsCadlag X) (h0 : X 0 = 0)
    (b x : ℝ) (hb : 0 < b) (hx : x∈Icc 0 b) :
    let U := Noba2021.firstAbove (fun t (_ : Unit) => x+X t) b ()
    let Y (t : ℝ≥0) := b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
    (∀ t : ℝ≥0, (t:WithTop ℝ≥0)<U → Y t=x+X t) ∧
    ∀ s : ℝ≥0, U=(s:WithTop ℝ≥0) →
      let Xs (t : ℝ≥0) := X (s+t)-X s
      ∀ t : ℝ≥0, Y (s+t)=b-(LevyExtrema.SBA.runSup Xs t-Xs t) := by
  dsimp only
  let W (t : ℝ≥0) (_ : Unit) := x+X t
  let U := Noba2021.firstAbove W b ()
  let Y (t : ℝ≥0) := b-(max (b-x) (LevyExtrema.SBA.runSup X t)-X t)
  have ht (s : ℝ≥0) : BddAbove (X '' Icc 0 s) := by
    obtain ⟨B,hB,h⟩ := Noba2021.Bridges.cadlagCompactBound X hX s
    exact ⟨B,fun _ ⟨t,ht,he⟩ => he ▸ (le_abs_self _).trans (h t ht.2)⟩
  have hn (s : ℝ≥0) : (X '' Icc 0 s).Nonempty :=
    ⟨X 0,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩
  have hU₀ := Noba2021.Bridges.strictPassageContact W () b
    (fun t => continuousWithinAt_const.add (hX t).1)
  have hBefore (t : ℝ≥0) (hT : (t:WithTop ℝ≥0) < U) : X t ≤ b-x := by
    rcases eq_or_lt_of_le (show (0:ℝ≥0) ≤ t from bot_le) with h | h
    · subst t
      linarith [hx.2]
    · have hp := hU₀.1 t h hT
      dsimp [W] at hp
      linarith
  constructor
  · intro t hT
    have hh : LevyExtrema.SBA.runSup X t ≤ b-x := by
      apply csSup_le (hn t)
      rintro s ⟨s',hs',rfl⟩
      exact hBefore s' ((WithTop.coe_le_coe.mpr hs'.2).trans_lt hT)
    change Y t = x+X t
    dsimp [Y]
    rw [max_eq_left hh]
    ring
  · intro s hs
    change U=(s:WithTop ℝ≥0) at hs
    let V (t : ℝ≥0) := X (s+t)-X s
    intro t
    have hXs : b-x ≤ X s := by
      have hh := hU₀.2 s hs
      dsimp [W] at hh
      linarith
    have hRec (t : ℝ≥0) (ht : t < s) : X t ≤ X s :=
      (hBefore t (by rw [hs]; exact WithTop.coe_lt_coe.mpr ht)).trans hXs
    have hR := Noba2021.Bridges.runningSupRestartAtRecord X s t hRec (ht _)
    have hBd : BddAbove (V '' Icc 0 t) := by
      obtain ⟨B,hB⟩ := ht (s+t)
      refine ⟨B-X s,?_⟩
      rintro _ ⟨r,hr,rfl⟩
      exact sub_le_sub_right (hB ⟨s+r,⟨bot_le,add_le_add le_rfl hr.2⟩,rfl⟩) _
    have hVN : 0 ≤ LevyExtrema.SBA.runSup V t := by
      have H := le_csSup hBd (show V 0 ∈ V '' Icc 0 t from ⟨0,⟨bot_le,bot_le⟩,rfl⟩)
      change (0:ℝ) ≤ sSup (V '' Icc 0 t)
      simpa [V] using H
    change Y (s+t)=b-(LevyExtrema.SBA.runSup V t-V t)
    dsimp only [Y]
    rw [hR,max_eq_right (hXs.trans (by linarith))]
    dsimp [V]
    ring
