-- Prove2me | solution 1 for IspL2.onL2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @LG
-- created : 2026-12-04T19:36:56.140902+00:00
-- url     : https://prove2.me/submissions/3f203558-b75b-4fef-9ede-b46e8d28797c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_ef.hex_47.Def_IspL2_Statement
import Theorems.hex_5e.hex_48.Thm_IspL2_exists_tower
import Theorems.hex_68.hex_f0.Thm_IspL2_tower_no_invariant_subspace

open IspL2

/-- Top-level reduction of the mission goal: combine the abstract tower construction with the
limit step. -/
theorem solution : OnL2 := by
  obtain ⟨𝕋⟩ := exists_tower
  obtain ⟨T, hT⟩ := tower_no_invariant_subspace 𝕋
  exact ⟨T, hT⟩
