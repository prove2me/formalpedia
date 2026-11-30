-- Prove2me | solution 1 for GlobalTheory.LatticeQuotUniq.measurableSet_image_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:08.34159+00:00
-- url     : https://prove2.me/submissions/12e3ba72-5edf-49d8-9520-0e564c1005c6

import Mathlib
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_eb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InvariantProbabilityLatticeQuotientUnique
import Theorems.hex_79.hex_4c.Thm_GlobalTheory_LatticeQuotUniq_preimage_image_cls

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped Pointwise Topology ENNReal
open GlobalTheory GlobalTheory.LatticeQuotUniq
open GlobalTheory.AutQuotCheck
variable {G : Type} [Group G] [MeasurableSpace G] (Γ : Subgroup G)
namespace GlobalTheory.LatticeQuotUniq
theorem _root_.solution [MeasurableMul G] [Countable Γ] {A : Set G} (hA : MeasurableSet A) :
    MeasurableSet (cls Γ '' A) := by
  show MeasurableSet (cls Γ ⁻¹' (cls Γ '' A))
  rw [preimage_image_cls]
  exact MeasurableSet.iUnion fun γ => measurable_const_mul _ hA
end GlobalTheory.LatticeQuotUniq
