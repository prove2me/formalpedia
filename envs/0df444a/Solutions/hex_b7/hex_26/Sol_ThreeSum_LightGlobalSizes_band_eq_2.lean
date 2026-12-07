-- Prove2me | solution 2 for ThreeSum.LightGlobalSizes.band_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:56:09.970239+00:00
-- url     : https://prove2.me/submissions/6b48350f-4d79-4d79-8297-1f31938c134f

import Definitions.hex_00.hex_1d.Def_Submission_ThreeSum_LightNatPower
import Definitions.hex_f5.hex_6d.Def_Submission_ThreeSum_LightSmallDivide
import Definitions.hex_aa.hex_73.Def_Submission_ThreeSum_BandScales
import Definitions.hex_4f.hex_6a.Def_Submission_ThreeSumApsp_Lang_Lib_Sqrt
import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
import Definitions.hex_e7.hex_f6.Def_Submission_ThreeSum_LightGlobalSizes
set_option autoImplicit false
open ThreeSum ThreeSum.LightGlobalSizes
set_option maxHeartbeats 1000000
open Light LocalCoverBounds
variable {lim : Limits} {P : Program} {d : ℕ}
theorem solution (C J mu : ℕ) : band C J mu = root C J ⌈/⌉ divisor mu := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
