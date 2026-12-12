-- Prove2me | solution 1 for SpatialZ2GibbsBridgeV2.mul_swap_bc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:53:43.971698+00:00
-- url     : https://prove2.me/submissions/93f40076-f5d0-40df-adc5-c70f214d9feb

import Mathlib
import Definitions.hex_a9.hex_8a.Def_SpatialZ2GibbsBridgeV2_89X964

open SpatialZ2GibbsBridgeV2

theorem solution (a b c : Int) : a * b * c = a * c * b := by ring
