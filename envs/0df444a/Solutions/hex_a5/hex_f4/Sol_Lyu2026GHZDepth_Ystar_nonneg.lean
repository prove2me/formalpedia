-- Prove2me | solution 1 for Lyu2026GHZDepth.Ystar_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:20:25.49784+00:00
-- url     : https://prove2.me/submissions/37d02466-8fff-41a9-b0ff-87aadb8bfbb8

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib
open Lyu2026GHZDepth

open Finset

theorem solution (N k : ℕ) : 0 ≤ Ystar N k := by
  unfold Ystar
  apply Real.sInf_nonneg
  rintro _ ⟨y, hy, rfl⟩
  exact Finset.sum_nonneg (fun A _ => hy.1 A)


