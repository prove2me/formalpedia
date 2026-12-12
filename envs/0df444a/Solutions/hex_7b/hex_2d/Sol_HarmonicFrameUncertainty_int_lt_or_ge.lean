-- Prove2me | solution 1 for HarmonicFrameUncertainty.int_lt_or_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:40:09.228846+00:00
-- url     : https://prove2.me/submissions/3423226a-5469-41b1-80f7-a4806148353a

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem solution (a b : Int) : a < b ∨ b ≤ a :=
  if h : a < b then Or.inl h else Or.inr (by omega)
