-- Prove2me | solution 1 for OV87.pg32_all_35_lines_dominate_B
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:30:03.543304+00:00
-- url     : https://prove2.me/submissions/72910e20-7fb8-46c7-8445-ec4a402478a8

import Definitions.hex_dd.hex_68.Def_OV87

open OV87 in
theorem solution :
    projLines.all (fun x =>
      (incMask x.1 ||| incMask x.2.1 ||| incMask x.2.2) == full15) = true := by
  decide
