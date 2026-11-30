-- Prove2me | solution 1 for GroundTheory.PAdicHodge.apfIndex_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:48:18.920144+00:00
-- url     : https://prove2.me/submissions/feb44aeb-dfbd-4117-9a54-dff88386a965

import Mathlib
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Theorems.hex_21.hex_e6.Thm_GroundTheory_PAdicHodge_upperSupFixing_antitone
import Theorems.hex_30.hex_06.Thm_GroundTheory_PAdicHodge_relIndex_ne_zero_of_isOpen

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
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.LocalField ValuativeRel IntermediateField
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  (Ω : Type*) [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
  (L : IntermediateField K Ω)
variable {K Ω L}
variable [IsGalois K Ω]
namespace GroundTheory.PAdicHodge
theorem _root_.solution (hL : IsAPF K Ω L) : Monotone (apfIndex K Ω L) := by
  intro u u' h
  exact Subgroup.relIndex_le_of_le_left (upperSupFixing_antitone h)
    (relIndex_ne_zero_of_isOpen (hL u') _)
end GroundTheory.PAdicHodge
