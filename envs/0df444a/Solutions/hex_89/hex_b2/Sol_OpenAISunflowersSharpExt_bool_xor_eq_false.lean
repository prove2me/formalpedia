-- Prove2me | solution 1 for OpenAISunflowersSharpExt.bool_xor_eq_false
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:04:31.583748+00:00
-- url     : https://prove2.me/submissions/49aae3a8-ba3f-4930-b37d-e7196b34d9ac

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (a b : Bool) (h : xor a b = false) : a = b := by
  cases a <;> cases b <;> simp_all
