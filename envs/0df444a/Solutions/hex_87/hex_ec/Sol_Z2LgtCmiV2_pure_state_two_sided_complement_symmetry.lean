-- Prove2me | solution 1 for Z2LgtCmiV2.pure_state_two_sided_complement_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T17:07:59.744356+00:00
-- url     : https://prove2.me/submissions/2516d684-5daf-49a5-85cc-5db01d42e0b3

import Definitions.hex_4b.hex_5e.Def_Z2LgtCmiV2_8E49RH

open Z2LgtCmiV2

theorem solution
    (sAB sBC sB sABC sABp sBCp sBp sABCp : Int)
    (h1 : sAB = sBCp) (h2 : sBC = sABp) (h3 : sB = sABCp) (h4 : sABC = sBp) :
    (sAB + sBC - sB - sABC) = (sABp + sBCp - sBp - sABCp) := by
  omega
