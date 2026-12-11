-- Prove2me | solution 2 for SunflowerBehrendV2.BitVecF2.bxor_cancel_right
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:58:15.299833+00:00
-- url     : https://prove2.me/submissions/a3fbec92-81c4-4e3e-99e7-aff3e32dc09f

import Definitions.hex_e6.hex_83.Def_SunflowerBehrendV2_96WSSE

open SunflowerBehrendV2 SunflowerBehrendV2.IntVec SunflowerBehrendV2.BitVecF2 IntVec BitVecF2

theorem solution {b : Nat} (u v : BitVecF2 b) :
    bxor (bxor u v) v = u := by
  induction u with
  | nil => cases v; rfl
  | cons x rest ih =>
      cases v with | cons y rest' =>
      simp only [bxor, ih rest']
      cases x <;> cases y <;> rfl
