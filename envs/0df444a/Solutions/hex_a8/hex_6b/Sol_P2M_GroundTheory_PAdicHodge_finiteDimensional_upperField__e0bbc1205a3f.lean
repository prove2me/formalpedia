-- Prove2me | solution 1 for P2M_GroundTheory_PAdicHodge_finiteDimensional_upperField__e0bbc1205a3f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:46.821507+00:00
-- url     : https://prove2.me/submissions/bc373668-1351-4443-b871-555a94e03c53

import Mathlib
import Definitions.hex_b1.hex_e4.Def_GroundTheory_PAdicHodge_FieldOfNormsRam
import Definitions.hex_61.hex_6f.Def_GroundTheory_PAdicHodge_FieldOfNormsLocal
import Definitions.hex_56.hex_01.Def_GroundTheory_LocalFields_ExamplesCharZero
import Definitions.hex_65.hex_2c.Def_GroundTheory_PAdicHodge_FieldOfNormsAPF
import Theorems.hex_30.hex_7b.Thm_GroundTheory_PAdicHodge_finiteDimensional_upperField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel Filter Topology IntermediateField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsGalois K Ω]
variable {L : IntermediateField K Ω} [IsGalois K L]
variable (hL : IsAPF K Ω L)
include hL
namespace GroundTheory.PAdicHodge
theorem _root_.solution (u : ℝ) : FiniteDimensional K (upperField K Ω L u) :=
  finiteDimensional_upperField hL u
end GroundTheory.PAdicHodge
