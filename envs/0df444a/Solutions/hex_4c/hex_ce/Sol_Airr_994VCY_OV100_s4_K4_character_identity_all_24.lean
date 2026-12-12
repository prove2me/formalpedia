-- Prove2me | solution 1 for Airr_994VCY.OV100.s4_K4_character_identity_all_24
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:25:08.620436+00:00
-- url     : https://prove2.me/submissions/2db0ce1e-9f78-490a-aa97-c5060fdbbf6d

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution :
    perms4.map (fun p => chi22 p - chi211 p + chi1111 p) =
    perms4.map (fun p => 2 * psiPairs p - 2 * chi211 p) := by
  decide
