-- Prove2me | solution 1 for Airr_994VCY.OV100.c31_zero_diag_5_3_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:27:58.555529+00:00
-- url     : https://prove2.me/submissions/6685c673-aad4-4a40-8ce6-87843e17f662

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (X4 S3sq : Int) (hX : X4 = 9 - S3sq) (hS : 0 ≤ S3sq) :
    18 - 2 * X4 = 2 * S3sq ∧ 0 ≤ 18 - 2 * X4 :=
  ⟨by omega, by omega⟩
