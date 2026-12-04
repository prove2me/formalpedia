-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.cmIntegralityThree
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T19:38:06.872878+00:00
-- url     : https://prove2.me/submissions/7394e6af-d339-4739-a4c0-4ebffe25bfd2

import Definitions.hex_1a.hex_b2.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgClose
import Definitions.hex_86.hex_a4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgStatus
import Theorems.hex_01.hex_f1.Thm_GlobalTheory_HondaCM3_cm3
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
theorem solution : Formalism.L2.Th1.CM.CM3 := by
  exact GlobalTheory.HondaCM3.cm3
