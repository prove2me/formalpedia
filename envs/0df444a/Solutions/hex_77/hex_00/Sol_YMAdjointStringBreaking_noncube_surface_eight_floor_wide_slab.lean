-- Prove2me | solution 1 for YMAdjointStringBreaking.noncube_surface_eight_floor_wide_slab
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:28:24.049662+00:00
-- url     : https://prove2.me/submissions/1ef9e3a0-bd18-40e1-8325-551752d557c0

import Definitions.hex_32.hex_1c.Def_StringBreakingCerts_924BYJ

open YMAdjointStringBreaking

theorem solution (s0 y0 y1 : Nat)
    (hs : 6 <= s0) (h0 : 1 <= y0) (h1 : 1 <= y1) : 8 <= s0 + y0 + y1 := by
  exact Nat.add_le_add (Nat.add_le_add hs h0) h1
