-- Prove2me | solution 1 for ThreeSum.EncodedColorStageCosts.finish_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T14:20:01.616952+00:00
-- url     : https://prove2.me/submissions/303edd11-6303-4855-8d21-27e7f0e0a4e1

import Definitions.hex_31.hex_0d.Def_Submission_ThreeSum_EncodedColorWantedCosts
import Definitions.hex_7b.hex_57.Def_Submission_ThreeSum_EncodedColorPrimeReadyData
import Definitions.hex_1e.hex_62.Def_Submission_ThreeSum_EncodedColorStageCosts
import Theorems.hex_f4.hex_41.Thm_ThreeSum_LightKaratsuba_ProductAt_bound
import Theorems.hex_23.hex_a9.Thm_ThreeSum_SourceFiniteCosts_finish_le


set_option autoImplicit false
open ThreeSum ThreeSum.EncodedColorStageCosts
open Scales BandScales ArithmeticStageBounds
namespace ThreeSum.EncodedColorStageCosts
theorem _root_.solution {base bound NL NR n : ℕ} (hn : 0 < n)
    (hb : base ≤ bound) (hNL : NL ≤ n) (hNR : NR ≤ n) :
    LightSourceControlsHost.finish base NL NR (bandSize n)
      (microHalf (inputBits n)) (blockCount (inputBits n)) (mu n) ≤ SourceFiniteCosts.finish bound n := by
  apply (SourceFiniteCosts.finish_le hn hNL hNR).trans
  unfold SourceFiniteCosts.finish
  omega
end ThreeSum.EncodedColorStageCosts
