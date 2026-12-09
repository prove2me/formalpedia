-- Prove2me | solution 1 for OpenAISunflowersSharpExt.bool_xor_false
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:03:46.609727+00:00
-- url     : https://prove2.me/submissions/a6ad0a93-f6ec-4248-9a46-756533700a3e

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (a : Bool) : xor a false = a := by
  cases a <;> rfl
