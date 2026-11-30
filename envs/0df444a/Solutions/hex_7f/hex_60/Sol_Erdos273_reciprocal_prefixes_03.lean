-- Prove2me | solution 1 for Erdos273.reciprocal_prefixes_03
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T21:14:44.066504+00:00
-- url     : https://prove2.me/submissions/30b97b6a-bc33-4650-98c5-6231e29a51f3

import Definitions.hex_dd.hex_7e.Def_Erdos273_reciprocal_certificate
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Erdos273



private theorem checked_fourth_3_2_1_0 : fourthCertificate 3 2 1 0 = true := by decide +kernel

private theorem checked_fourth_3_2_1_1 : fourthCertificate 3 2 1 1 = true := by decide +kernel

end Erdos273

open Erdos273

theorem solution :
    (fourthCertificate 3 2 1 0 = true) ∧
    (fourthCertificate 3 2 1 1 = true) :=
  ⟨Erdos273.checked_fourth_3_2_1_0, Erdos273.checked_fourth_3_2_1_1⟩
