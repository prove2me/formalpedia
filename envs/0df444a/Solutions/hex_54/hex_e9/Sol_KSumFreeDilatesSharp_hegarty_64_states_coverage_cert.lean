-- Prove2me | solution 1 for KSumFreeDilatesSharp.hegarty_64_states_coverage_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:23:39.135267+00:00
-- url     : https://prove2.me/submissions/69ebd9f7-4965-459b-a369-0a40218261a5

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem solution : checkAll64States = true := by
  decide
