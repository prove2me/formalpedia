-- Prove2me | solution 1 for Airr_994VCY.OV100.vec3_lagrange_identity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T14:26:03.905426+00:00
-- url     : https://prove2.me/submissions/dde2cdb7-67fc-42d4-aba2-feaa5969a867

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY
import Mathlib.Tactic.Ring
open Airr_994VCY.OV100

theorem solution (b s : Vec3) :
    Vec3.crossNorm2 b s + Vec3.dot b s * Vec3.dot b s = Vec3.norm2 b * Vec3.norm2 s := by
  simp only [Vec3.crossNorm2, Vec3.dot, Vec3.norm2]
  ring
