-- Prove2me | solution 1 for GroundTheory.PAdicHodge.fixingSubgroup_upperField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:35.450068+00:00
-- url     : https://prove2.me/submissions/451385d2-255c-4004-8a04-ca8fa532210b

import Mathlib
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Theorems.hex_c6.hex_12.Thm_GroundTheory_PAdicHodge_isClosed_upperSupFixing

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
theorem _root_.solution (hL : IsAPF K Ω L) (u : ℝ) :
    (upperField K Ω L u).fixingSubgroup = upperSupFixing K Ω L u :=
  InfiniteGalois.fixingSubgroup_fixedField ⟨upperSupFixing K Ω L u, isClosed_upperSupFixing hL u⟩
end GroundTheory.PAdicHodge
