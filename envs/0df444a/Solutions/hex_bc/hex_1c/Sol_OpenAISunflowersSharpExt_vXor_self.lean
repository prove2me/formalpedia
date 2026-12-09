-- Prove2me | solution 1 for OpenAISunflowersSharpExt.vXor_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:05:17.377038+00:00
-- url     : https://prove2.me/submissions/fa6ddbe2-3a54-481d-996d-7214150fd975

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_7e.hex_46.Thm_OpenAISunflowersSharpExt_bool_xor_self

open OpenAISunflowersSharpExt

theorem solution {b : Nat} (u : Vec2 b) : vXor u u = vZero := by
  funext i; exact bool_xor_self (u i)
