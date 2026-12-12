-- Prove2me | solution 1 for Airr_994VCY.OV100.c31_double_zero_sos_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:27:02.188619+00:00
-- url     : https://prove2.me/submissions/7a516dcd-8976-45e6-9042-1c570d2076f6

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (D12 D14 trQ2 sQs Q14 Ccross : Int)
    (hQ14 : 24 * Q14 = 24 * trQ2 - 12 * sQs + D14)
    (hCr : 3 * Ccross = 8 * D12 - 3 * sQs) :
    144 * D12 - 2 * D14 + 24 * trQ2 - 48 * sQs =
    24 * Q14 + 36 * Ccross + 3 * (16 * D12 - D14) := by
  omega
