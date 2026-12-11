-- Prove2me | solution 1 for Mata2024.Bridges.reflectedClockFromDrawdown
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:53:15.123909+00:00
-- url     : https://prove2.me/submissions/2c0957bb-0d58-4f53-87f8-acab8b04a276

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (b : ℝ) (Z : ℝ≥0→ℝ) (h0 : Z 0 < b) :
    let Y (t : ℝ≥0) (_ : Unit) := b-Z t
    Mata2024.strictBelow Y 0 () = Noba2021.firstAbove (fun t (_ : Unit) => Z t) b () ∧
    Mata2024.weakBelow Y 0 () = sInf {t : WithTop ℝ≥0 | ∃ s : ℝ≥0, b ≤ Z s ∧ t=(s:WithTop ℝ≥0)} := by
  dsimp only
  constructor
  · unfold Mata2024.strictBelow Noba2021.firstAbove
    congr 1
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      have hpos : 0<t := by
        by_contra hn
        rw [show t=0 from le_antisymm (not_lt.mp hn) bot_le] at ht
        exact (sub_neg.mp ht).not_ge h0.le
      exact ⟨t,hpos,sub_neg.mp ht,rfl⟩
    · rintro ⟨t,_,ht,rfl⟩
      exact ⟨t,sub_neg.mpr ht,rfl⟩
  · unfold Mata2024.weakBelow
    congr 1
    ext z
    simp only [mem_setOf_eq,sub_nonpos]
