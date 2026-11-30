-- Prove2me | solution 1 for GlobalTheory.Chamber.ConstEps.finrank_aP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:41:36.734164+00:00
-- url     : https://prove2.me/submissions/74ada511-02af-458a-a8e1-ba0cb2f9c198

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ResidueSumHyperplaneZeroStatement
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RootsWeightsPairwiseIndependentStatement
import Definitions.hex_29.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicResidueSumZeroStatement
import Definitions.hex_b6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonSumLeviZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber Filter Topology
open scoped InnerProductSpace ContDiff Classical
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.ConstEps
variable {k : ℕ}
namespace GlobalTheory.Chamber.ConstEps
theorem _root_.solution {P : Finset (SV k)} (h : IsPar P) : Module.finrank ℝ (aP P) = P.card := by
  have hli : LinearIndepOn ℝ (vec (k := k)) (P : Set (SV k)) := by
    rw [linearIndepOn_iff_notMem_span]
    intro u hu
    have := h.vec_notMem (mem_coe.1 hu)
    rwa [aP, coe_erase] at this
  have := finrank_span_eq_card (R := ℝ) hli
  rw [aP, Set.image_eq_range, this]
  simp
end GlobalTheory.Chamber.ConstEps
