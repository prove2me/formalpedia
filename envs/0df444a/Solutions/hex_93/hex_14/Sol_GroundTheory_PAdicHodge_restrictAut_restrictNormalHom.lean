-- Prove2me | solution 1 for GroundTheory.PAdicHodge.restrictAut_restrictNormalHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:28:51.001132+00:00
-- url     : https://prove2.me/submissions/2477f17c-6b18-4715-959c-98e85c5abd9a

import Mathlib
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_12.hex_15.Def_GroundTheory_PAdicHodge_FieldOfNormsUpper
import Theorems.hex_20.hex_40.Thm_GroundTheory_LocalField_restrictAut_apply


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
variable {K Ω}
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel Ω]
  [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
namespace GroundTheory.PAdicHodge
theorem _root_.solution {M M' : IntermediateField K Ω} [Normal K M] [Normal K M']
    (h : M ≤ M') (σ : Gal(Ω/K)) :
    restrictAut h (AlgEquiv.restrictNormalHom M' σ) = AlgEquiv.restrictNormalHom M σ := by
  ext x
  rw [restrictAut_apply, AlgEquiv.restrictNormalHom_apply, AlgEquiv.restrictNormalHom_apply]
end GroundTheory.PAdicHodge
