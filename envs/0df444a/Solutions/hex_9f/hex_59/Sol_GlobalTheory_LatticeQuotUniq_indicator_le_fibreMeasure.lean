-- Prove2me | solution 1 for GlobalTheory.LatticeQuotUniq.indicator_le_fibreMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:03.11856+00:00
-- url     : https://prove2.me/submissions/9cd9cd9a-4772-438c-aa1e-89cdb297dcec

import Mathlib
import Definitions.hex_b7.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_RightInvariantOfCovolume
import Definitions.hex_eb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_InvariantProbabilityLatticeQuotientUnique
import Theorems.hex_d3.hex_db.Thm_GlobalTheory_LatticeQuotUniq_fibreMeasure_apply
import Theorems.hex_2b.hex_4d.Thm_GlobalTheory_AutQuotCheck_measurable_cls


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
theorem _root_.solution {s : Set (Quotient (QuotientGroup.rightRel Γ))} (hs : MeasurableSet s)
    (q : Quotient (QuotientGroup.rightRel Γ)) :
    s.indicator 1 q ≤ fibreMeasure Γ q (cls Γ ⁻¹' s) := by
  induction q using Quotient.inductionOn with
  | h g =>
    rw [show fibreMeasure Γ (Quotient.mk _ g) _ = _ from fibreMeasure_apply Γ g (measurable_cls Γ hs)]
    refine le_trans ?_ (ENNReal.le_tsum (1 : Γ))
    by_cases hg : (Quotient.mk _ g) ∈ s
    · rw [Set.indicator_of_mem hg, Set.indicator_of_mem (by simpa using hg)]; simp
    · rw [Set.indicator_of_notMem hg]; exact zero_le
end GlobalTheory.LatticeQuotUniq
