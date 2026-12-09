-- Prove2me | solution 1 for WoodallTropicalFarkas.general_ideal_md_ge_one
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:53:30.97047+00:00
-- url     : https://prove2.me/submissions/3a5a266b-070a-46e7-a60e-dee15e25debe

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution (a cA b bPriv eIn : Int)
    (hpriv : b - bPriv <= eIn)
    (hmd : a - bPriv + cA >= 1) :
    a + cA - b + eIn >= 1 := by
  omega
