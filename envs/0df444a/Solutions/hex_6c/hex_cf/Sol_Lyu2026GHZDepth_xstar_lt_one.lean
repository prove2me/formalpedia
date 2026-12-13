-- Prove2me | solution 1 for Lyu2026GHZDepth.xstar_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:22:32.329847+00:00
-- url     : https://prove2.me/submissions/a8ee37a5-73cc-46c9-b213-81a91dd5782e

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib
open Lyu2026GHZDepth

open Finset

theorem solution (N k : ℕ) : xstar N k < 1 := by
  have hY : 0 ≤ Ystar N k := by
    unfold Ystar
    apply Real.sInf_nonneg
    rintro _ ⟨y, hy, rfl⟩
    exact Finset.sum_nonneg (fun A _ => hy.1 A)
  unfold xstar
  have h2 : (0:ℝ) < 2 ^ N := by positivity
  rw [div_lt_one (by linarith)]
  linarith


