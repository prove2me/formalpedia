-- Prove2me | solution 2 for WorkbookCorrected.plus_1671
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T01:56:13.771641+00:00
-- url     : https://prove2.me/submissions/bfb3efc7-5b79-4db0-858a-8b0c06aa54e6

import Mathlib.Tactic.NormNum
theorem solution : 100 + 198 + 294 + 388 + 480 + 570 + 658 + 744 + 828 + 910 + 990 + 1068 + 1144 + 1218 + 1290 + 1360 + 1428 + 1494 + 1558 + 1620 + 1680 + 1738 + 1794 + 1848 + 1900 + 1950 + 1998 + 2044 + 2088 + 2130 + 2170 + 2208 + 2244 + 2278 + 2310 + 2340 + 2368 + 2394 + 2418 + 2440 + 2460 + 2478 + 2494 + 2508 + 2520 + 2530 + 2538 + 2544 + 2548 + 2550 = 85850 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
