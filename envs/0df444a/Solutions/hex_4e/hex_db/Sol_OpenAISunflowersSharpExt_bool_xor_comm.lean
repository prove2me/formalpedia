-- Prove2me | solution 1 for OpenAISunflowersSharpExt.bool_xor_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:04:14.805898+00:00
-- url     : https://prove2.me/submissions/8e359027-b07a-4869-82c3-fefa72f7e4c9

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (a b : Bool) : xor a b = xor b a := by
  cases a <;> cases b <;> rfl
