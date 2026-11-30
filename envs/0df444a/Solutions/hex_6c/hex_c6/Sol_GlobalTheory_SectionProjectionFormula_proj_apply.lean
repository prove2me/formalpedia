-- Prove2me | solution 1 for GlobalTheory.SectionProjectionFormula.proj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:46:17.390841+00:00
-- url     : https://prove2.me/submissions/27443d3f-ea43-40ff-b136-c8ad1ab728ac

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
namespace GlobalTheory.SectionProjectionFormula
theorem _root_.solution (πA : G →* A) (πB : (i : ι) → G →* B i) (x : G) :
    proj πA πB x = (πA x, fun i => πB i x) := rfl
end GlobalTheory.SectionProjectionFormula
