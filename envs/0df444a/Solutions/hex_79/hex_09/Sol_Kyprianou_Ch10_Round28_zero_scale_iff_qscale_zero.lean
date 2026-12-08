-- Prove2me | solution 1 for Kyprianou.Ch10.Round28.zero_scale_iff_qscale_zero
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-08T19:31:21.720512+00:00
-- url     : https://prove2.me/submissions/e3e85d20-774b-4063-9a50-b8cc54e8f5c2

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction)
open Kyprianou.Ch10.StageDExercises (IsZeroScaleFunction)
-- CARD-PREAMBLE-END

theorem solution :
    ∀ (T : Mechanism.Parameters) (W : Time → ℝ),
      IsZeroScaleFunction T W ↔ IsScaleFunction T 0 W := by
  intro T W
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro θ hθ
    have hθ' : (0 : ℝ) < Mechanism.psi T θ := hθ
    have he := h.2 θ hθ'
    rw [he]
    simp
  · intro h
    refine ⟨h.1, ?_⟩
    intro θ hθ
    have hθ' : (0 : ℝ) < Mechanism.psi T θ := hθ
    have he := h.2 θ hθ'
    rw [he]
    simp
