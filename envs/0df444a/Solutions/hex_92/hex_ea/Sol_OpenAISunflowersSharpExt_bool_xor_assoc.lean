-- Prove2me | solution 1 for OpenAISunflowersSharpExt.bool_xor_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:03:58.055786+00:00
-- url     : https://prove2.me/submissions/1cc52f92-d446-44ca-beb8-cb2d446763d5

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F

open OpenAISunflowersSharpExt

theorem solution (a b c : Bool) : xor (xor a b) c = xor a (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl
