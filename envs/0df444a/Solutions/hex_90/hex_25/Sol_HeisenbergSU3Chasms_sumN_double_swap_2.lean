-- Prove2me | solution 2 for HeisenbergSU3Chasms.sumN_double_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:03:22.147795+00:00
-- url     : https://prove2.me/submissions/3b7dc590-233d-461f-ab55-87a1e6767f77

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6
import Theorems.hex_14.hex_98.Thm_HeisenbergSU3Chasms_sumN_rect_swap

open HeisenbergSU3Chasms

theorem solution (n : Nat) (f : Nat → Nat → Rat) :
    sumN n (fun i => sumN n (fun j => f i j)) =
    sumN n (fun j => sumN n (fun i => f i j)) :=
  sumN_rect_swap n n f
