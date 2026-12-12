-- Prove2me | solution 1 for Airr_994VCY.OV100.rank2_c22_half_equiv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:26:04.763248+00:00
-- url     : https://prove2.me/submissions/dfb47c0e-35ca-460a-a9e0-93a88cf86c00

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (cphi e1K4 : Int) :
    2 * e1K4 ≤ cphi ↔ cphi ≤ 2 * (cphi - e1K4) := by
  constructor <;> intro h <;> omega
