-- Prove2me | solution 2 for PositivityTheory.ThK.SiegelT.cont_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T06:45:34.639211+00:00
-- url     : https://prove2.me/submissions/5e7afac4-6a9f-4b13-a543-28df56ebcd62

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_6d.hex_4e.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SiegelTransportAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SiegelT
open Matrix GlobalTheory.WeilM Topology Filter
variable {R : Type} [TopologicalSpace R] [T2Space R] {κ κ' : Type}
omit [T2Space R]
theorem solution : Continuous fun z : κ ⊕ κ' → R => z ∘ Sum.inr := by
  try intros
  first | fun_prop | continuity | measurability | simp | simp_all
