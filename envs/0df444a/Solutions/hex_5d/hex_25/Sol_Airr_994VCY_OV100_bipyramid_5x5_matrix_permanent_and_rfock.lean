-- Prove2me | solution 1 for Airr_994VCY.OV100.bipyramid_5x5_matrix_permanent_and_rfock
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:31:54.812539+00:00
-- url     : https://prove2.me/submissions/131e2759-d139-4c3f-bb16-ae904099dd35

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution :
    perm5E Y_bipy = ⟨768, 0⟩ ∧
    S5E Y_bipy = ⟨2496, 0⟩ ∧
    4 * (5 * 768 - 2496) = 7 * 768 := by
  decide
