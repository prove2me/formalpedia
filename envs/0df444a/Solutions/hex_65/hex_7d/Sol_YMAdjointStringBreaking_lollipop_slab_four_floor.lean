-- Prove2me | solution 1 for YMAdjointStringBreaking.lollipop_slab_four_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:27:22.163769+00:00
-- url     : https://prove2.me/submissions/d33d8f55-0e7e-4a90-8679-9d4ac61e450a

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem solution (c_len : Nat) (is_lollipop : Bool)
    (hc : 4 <= c_len) :
    4 <= (if is_lollipop then c_len + 1 else c_len) := by
  cases is_lollipop with
  | false => exact hc
  | true  => exact Nat.le_trans hc (Nat.le_succ c_len)
