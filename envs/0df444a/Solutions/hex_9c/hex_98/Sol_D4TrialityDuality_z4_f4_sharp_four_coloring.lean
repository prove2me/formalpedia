-- Prove2me | solution 1 for D4TrialityDuality.z4_f4_sharp_four_coloring
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:15:22.22457+00:00
-- url     : https://prove2.me/submissions/21352110-d68f-4485-b1f0-a41e91957ec2

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

open D4TrialityDuality

theorem solution :
    ([0,1].all fun v0 =>
      [0,1].all fun v1 =>
        [0,1].all fun v2 =>
          [0,1].all fun v3 =>
            [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)].all fun p =>
              z4SquareRainbow v0 v1 v2 v3 p.1 p.2) = true := by
  decide +kernel
