-- Prove2me | solution 1 for ThreeSum.LightGlobalSizes.localCount_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:40:34.114165+00:00
-- url     : https://prove2.me/submissions/a5523bfe-5dba-4d30-bbdd-b862e82ffab1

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
namespace ThreeSum.LightGlobalSizes
theorem _root_.solution (n : ℕ) : 0 < localCount n := Nat.choose_pos (by omega)
end ThreeSum.LightGlobalSizes
