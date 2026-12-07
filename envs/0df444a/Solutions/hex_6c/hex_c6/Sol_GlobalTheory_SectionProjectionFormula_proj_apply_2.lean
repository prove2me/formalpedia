-- Prove2me | solution 2 for GlobalTheory.SectionProjectionFormula.proj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:39:32.999345+00:00
-- url     : https://prove2.me/submissions/da49319a-439a-43b9-8c73-4a66b801d0af

import Mathlib
import Definitions.hex_5d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.SectionProjectionFormula
variable {ι : Type} [Fintype ι] {A : Type} {B : ι → Type} {G : Type}
  [Group G] [Group A] [∀ i, Group (B i)]
theorem solution (πA : G →* A) (πB : (i : ι) → G →* B i) (x : G) :
    proj πA πB x = (πA x, fun i => πB i x) := by 
  rfl
