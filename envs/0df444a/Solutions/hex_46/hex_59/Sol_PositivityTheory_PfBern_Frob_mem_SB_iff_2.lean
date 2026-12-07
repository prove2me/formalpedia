-- Prove2me | solution 2 for PositivityTheory.PfBern.Frob.mem_SB_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:30.197481+00:00
-- url     : https://prove2.me/submissions/c268e9d1-7c53-4d47-b3b1-fd30ee0b5d7b

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_78.hex_bb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_BernsteinUnitaryProducts_BernsteinTheoremA_FrobeniusReciprocity_PullHomeoApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.PfBern PositivityTheory.PfBern.Frob
theorem solution {X : Type*} [TopologicalSpace X] {f : X → ℂ} :
    f ∈ SB X ↔ IsLocallyConstant f ∧ HasCompactSupport f := by 
  exact Iff.rfl
