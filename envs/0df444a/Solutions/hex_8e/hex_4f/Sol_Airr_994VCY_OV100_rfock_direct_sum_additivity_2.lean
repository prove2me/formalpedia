-- Prove2me | solution 2 for Airr_994VCY.OV100.rfock_direct_sum_additivity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:28:32.067692+00:00
-- url     : https://prove2.me/submissions/a9ae98b2-fa1a-4cbf-8ff7-da4a02edd008

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (nA nB PA PB SA SB : Int) :
    (nA + nB) * (PA * PB) - (SA * PB + PA * SB) =
    (nA * PA - SA) * PB + PA * (nB * PB - SB) := by
  have h1 : (nA + nB) * (PA * PB) = nA * (PA * PB) + nB * (PA * PB) := Int.add_mul _ _ _
  have h2 : (nA * PA - SA) * PB = nA * (PA * PB) - SA * PB := by
    rw [Int.sub_mul, Int.mul_assoc]
  have h3 : PA * (nB * PB - SB) = nB * (PA * PB) - PA * SB := by
    rw [Int.mul_sub, Int.mul_left_comm PA nB PB]
  omega
