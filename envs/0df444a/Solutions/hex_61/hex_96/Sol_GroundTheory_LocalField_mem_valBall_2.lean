-- Prove2me | solution 2 for GroundTheory.LocalField.mem_valBall
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:51:39.35229+00:00
-- url     : https://prove2.me/submissions/597695b4-be1d-425f-9984-5c6979dc0456

import Mathlib
import Definitions.hex_58.hex_df.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeAndRangePowLe
import Definitions.hex_56.hex_01.Def_GroundTheory_LocalFields_ExamplesCharZero
import Definitions.hex_1d.hex_84.Def_GroundTheory_LocalFields_PadicLogSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open ValuativeRel IsLocalRing Topology Filter
open scoped WithZero
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
theorem solution {n : ℤ} {x : K} :
    x ∈ valBall K n ↔ normalizedValuation K x ≤ WithZero.exp (-n) := by 
  exact Iff.rfl
