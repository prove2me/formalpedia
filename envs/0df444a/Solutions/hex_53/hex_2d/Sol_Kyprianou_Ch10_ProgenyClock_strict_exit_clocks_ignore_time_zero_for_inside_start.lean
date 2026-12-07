-- Prove2me | solution 1 for Kyprianou.Ch10.ProgenyClock.strict_exit_clocks_ignore_time_zero_for_inside_start
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T11:35:59.725747+00:00
-- url     : https://prove2.me/submissions/5c3abde0-da00-4cdc-959f-b6b81ebd79bc

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

open Set
open scoped ENNReal NNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (w : Ω) (a : ℝ) (h0 : 0 ≤ X.path 0 w) (ha : X.path 0 w ≤ a) :
    Levy.firstStrictNegative X.path w = firstBelow X 0 w ∧
    sInf {t : Mass | t ≠ ⊤ ∧ a < X.path t.toNNReal w} = firstAbove X a w := by
  constructor
  · unfold Levy.firstStrictNegative firstBelow
    congr 1
    ext t
    change (t ≠ ⊤ ∧ X.path t.toNNReal w < 0) ↔
      (t ≠ ⊤ ∧ 0 < t ∧ X.path t.toNNReal w < 0)
    refine ⟨?_,fun h => ⟨h.1,h.2.2⟩⟩
    rintro ⟨hf,h⟩
    refine ⟨hf,?_,h⟩
    by_contra! hle
    have hz : t = 0 := le_antisymm hle zero_le
    exact h.not_ge (by simpa only [hz,ENNReal.toNNReal_zero] using h0)
  · unfold firstAbove
    congr 1
    ext t
    change (t ≠ ⊤ ∧ a < X.path t.toNNReal w) ↔
      (t ≠ ⊤ ∧ 0 < t ∧ a < X.path t.toNNReal w)
    refine ⟨?_,fun h => ⟨h.1,h.2.2⟩⟩
    rintro ⟨hf,h⟩
    refine ⟨hf,?_,h⟩
    by_contra! hle
    have hz : t = 0 := le_antisymm hle zero_le
    exact h.not_ge (by simpa only [hz,ENNReal.toNNReal_zero] using ha)

