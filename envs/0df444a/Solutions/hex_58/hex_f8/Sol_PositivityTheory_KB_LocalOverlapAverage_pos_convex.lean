-- Prove2me | solution 1 for PositivityTheory.KB.LocalOverlapAverage.pos_convex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:31:23.292135+00:00
-- url     : https://prove2.me/submissions/77462da2-54c3-4cc8-b2c2-ed75e26e78a2

import Definitions.hex_59.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_OverlapG
import Definitions.hex_e9.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_LowbdSmul
import Definitions.hex_23.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CompactLocalSets_MeasurableSetSimplex
import Theorems.hex_c0.hex_cc.Thm_PositivityTheory_KB_LocalOverlapAverage_actEq_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PositivityTheory.KB.LocalOverlapAverage.actEq_apply

set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.LocalOverlapAverage
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.LocalOverlapAverage
theorem _root_.solution : Convex ℝ (Pos L N) := by
  intro h hh k hk a b ha hb hab w
  rw [mat_add, mat_smul, mat_smul]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [zero_add] at hab
    subst hab
    simpa using hk w
  · exact ((hh w).smul ha').add_posSemidef ((hk w).posSemidef.smul hb)
end PositivityTheory.KB.LocalOverlapAverage
