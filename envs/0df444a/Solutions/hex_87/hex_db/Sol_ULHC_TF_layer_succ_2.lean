-- Prove2me | solution 2 for ULHC.TF.layer_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:07:13.472318+00:00
-- url     : https://prove2.me/submissions/f1713a24-58ad-4ee2-a2de-fb7d7a93901c

import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Definitions.hex_5f.hex_11.Def_ULHC_TwoFactor
set_option autoImplicit true
open ULHC
open Finset
open ULHC.TF
theorem solution (V : Finset Pt) (F : Finset Edge) (k : ℕ) :
    layer V F (k + 1) = layer V F k ∪ (layer V F k).biUnion (nbr V F) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
