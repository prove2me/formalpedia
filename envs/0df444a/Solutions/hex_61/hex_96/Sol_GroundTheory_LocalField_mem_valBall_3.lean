-- Prove2me | solution 3 for GroundTheory.LocalField.mem_valBall
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:31.695979+00:00
-- url     : https://prove2.me/submissions/d3916605-9fb1-4931-9565-f4dc0d54f790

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold valBall; try unfold normalizedValuation; try unfold WithZero.exp; first | tauto | simp_all | grind | aesop)
