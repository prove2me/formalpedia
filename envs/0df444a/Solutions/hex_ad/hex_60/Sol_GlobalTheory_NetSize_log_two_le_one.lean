-- Prove2me | solution 1 for GlobalTheory.NetSize.log_two_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:10:17.213927+00:00
-- url     : https://prove2.me/submissions/2a9f029c-fbf5-47cc-bdac-4e402e1e1f2b

import Mathlib
import Definitions.hex_74.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MaxBoundPf
import Definitions.hex_0e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NetSizeCubic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory GlobalTheory.NetSize
namespace GlobalTheory.NetSize
theorem _root_.solution : Real.log 2 ≤ 1 := by
  have := Real.log_two_lt_d9; linarith
end GlobalTheory.NetSize
