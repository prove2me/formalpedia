-- Prove2me | solution 1 for RefractedLevy2010.Bridges.upperClockExhaustion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:15:39.001035+00:00
-- url     : https://prove2.me/submissions/30c804ce-f4db-493a-b97b-bd79031d7c79

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_14.hex_8e.Thm_RefractedLevy2010_Bridges_cadlagCompactUpperBound

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ)
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (hL : ∀ ω t, 0 < t → ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l))
    (an : ℕ → ℝ) (hA : Monotone an) (hInf : Tendsto an atTop atTop)
    (L : Ω → ℝ≥0∞) :
    Monotone (fun n ω => min (L ω) (upper U (an n) ω)) ∧
    ∀ ω, (⨆ n, min (L ω) (upper U (an n) ω)) = L ω := by
  constructor
  · intro i j hij ω
    apply min_le_min le_rfl
    apply le_iInf₂
    intro t ht
    exact (iInf_le _ t).trans (iInf_le _ ⟨ht.1,(hA hij).trans_lt ht.2⟩)
  · intro ω
    let s := ⨆ n, min (L ω) (upper U (an n) ω)
    have hs : s ≤ L ω := iSup_le (fun n => min_le_left _ _)
    refine le_antisymm hs ?_
    by_contra! H
    have hsTop : s < ⊤ := H.trans_le le_top
    let T := s.toNNReal+1
    have hTs : s < (T : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hsTop.ne]
      exact ENNReal.coe_lt_coe.mpr (lt_add_of_pos_right _ zero_lt_one)
    obtain ⟨M,hM⟩ := Bridges.cadlagCompactUpperBound (fun t => U t ω) (hR ω) (hL ω) T
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_atTop.mp hInf) M)
    have hNU : (T : ℝ≥0∞) ≤ upper U (an N) ω := by
      apply le_iInf₂
      intro t ht
      have hf : T < t := by
        by_contra! h
        exact ht.2.not_ge ((hM t h).trans (hN N le_rfl))
      exact ENNReal.coe_le_coe.mpr hf.le
    exact (lt_min H (hTs.trans_le hNU)).not_ge (le_iSup (fun n => min (L ω) (upper U (an n) ω)) N)
