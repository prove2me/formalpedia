-- Prove2me | solution 2 for PositivityTheory.PfBern.Frob.mem_eqv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:53:28.915128+00:00
-- url     : https://prove2.me/submissions/7feda0aa-834a-4135-a2ed-b20cb12a6ed7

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
variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] [ContinuousConstSMul G X]
theorem solution {χ : G →* ℂˣ} {D : Distr X} :
    D ∈ eqv X χ ↔ ∀ (g : G) (f : SB X), D (transl g f) = (χ g : ℂ) * D f := by 
  exact Iff.rfl
