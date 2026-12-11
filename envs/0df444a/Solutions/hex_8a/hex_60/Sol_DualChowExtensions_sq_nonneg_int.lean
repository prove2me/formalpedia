-- Prove2me | solution 1 for DualChowExtensions.sq_nonneg_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:10:06.275481+00:00
-- url     : https://prove2.me/submissions/cee8a2bf-8d93-4955-9d9a-48aeb599f50e

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open DualChowExtensions

theorem solution (z : Int) : 0 ≤ z * z := by exact mul_self_nonneg z
