-- Prove2me | solution 1 for OpenAISunflowersSharpExt.vXor_involution
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:05:46.240797+00:00
-- url     : https://prove2.me/submissions/719721aa-b168-4e65-9ff1-15e0c3a716ea

import Definitions.hex_7e.hex_f3.Def_OpenAISunflowersSharpExt_92PT7F
import Theorems.hex_19.hex_c2.Thm_OpenAISunflowersSharpExt_vXor_assoc
import Theorems.hex_bc.hex_1c.Thm_OpenAISunflowersSharpExt_vXor_self
import Theorems.hex_c3.hex_ae.Thm_OpenAISunflowersSharpExt_vXor_zero

open OpenAISunflowersSharpExt

theorem solution {b : Nat} (u p : Vec2 b) : vXor (vXor u p) p = u := by
  rw [vXor_assoc, vXor_self, vXor_zero]
