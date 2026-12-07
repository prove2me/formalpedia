-- Prove2me | solution 2 for ThreeSum.LightHistogram.count_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:37.272544+00:00
-- url     : https://prove2.me/submissions/3219c844-eb92-45f2-87b9-fa7b981ffd6e

import Definitions.hex_5a.hex_4d.Def_Submission_ThreeSum_LightArray
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
import Definitions.hex_13.hex_dd.Def_Submission_ThreeSum_LightHistogram
set_option autoImplicit false
open ThreeSum ThreeSum.LightHistogram
open Light Finset
variable {lim : Limits} {P : Program} {d : ℕ}
theorem solution (key : ℕ → ℕ) (r : ℕ) : count key r 0 = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
