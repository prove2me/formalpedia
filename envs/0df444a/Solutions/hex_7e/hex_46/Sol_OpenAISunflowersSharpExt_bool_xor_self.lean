-- Prove2me | solution 1 for OpenAISunflowersSharpExt.bool_xor_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:03:35.226663+00:00
-- url     : https://prove2.me/submissions/5a80ca1c-b50b-4a7e-a5fe-e495bd48ced0

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (a : Bool) : xor a a = false := by
  cases a <;> rfl
