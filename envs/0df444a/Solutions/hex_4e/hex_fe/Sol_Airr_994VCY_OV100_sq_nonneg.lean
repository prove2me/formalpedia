-- Prove2me | solution 1 for Airr_994VCY.OV100.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:24:23.639551+00:00
-- url     : https://prove2.me/submissions/e4bec784-66ed-4d9f-b5ff-19f1afc09562

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
