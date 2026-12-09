-- Prove2me | solution 1 for OpenAISunflowersSharpExt.vXor_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:05:00.350406+00:00
-- url     : https://prove2.me/submissions/3e477398-87f3-4a3c-b7bd-5ccc88d6656b

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_4e.hex_db.Thm_OpenAISunflowersSharpExt_bool_xor_comm

open OpenAISunflowersSharpExt

theorem solution {b : Nat} (u v : Vec2 b) : vXor u v = vXor v u := by
  funext i; exact bool_xor_comm (u i) (v i)
