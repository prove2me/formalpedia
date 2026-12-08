-- Prove2me | solution 2 for OV87.pg32_all_35_lines_dominate_B
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:46:37.269629+00:00
-- url     : https://prove2.me/submissions/edc4b17e-2de7-4d08-84ad-f1158e325224

import Definitions.hex_dd.hex_68.Def_OV87

open OV87
theorem solution :
    projLines.all (fun x =>
      (incMask x.1 ||| incMask x.2.1 ||| incMask x.2.2) == full15) = true := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
