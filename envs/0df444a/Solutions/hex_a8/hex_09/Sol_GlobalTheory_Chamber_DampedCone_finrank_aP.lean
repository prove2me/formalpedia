-- Prove2me | solution 1 for GlobalTheory.Chamber.DampedCone.finrank_aP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:13:40.278517+00:00
-- url     : https://prove2.me/submissions/af11e8aa-8e12-493d-816d-56a6c871243e

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber GlobalTheory.Chamber.DampedCone
variable {k : ℕ}
namespace GlobalTheory.Chamber.DampedCone
theorem _root_.solution {P : Finset (SV k)} (h : IsPar P) : Module.finrank ℝ (aP P) = P.card := by
  have li : LinearIndepOn ℝ vec (P : Set (SV k)) := by
    rw [linearIndepOn_iff_notMem_span]
    intro u hu
    rw [show (P : Set (SV k)) \ {u} = ((P.erase u : Finset (SV k)) : Set (SV k)) by rw [Finset.coe_erase]]
    exact h.vec_notMem hu
  rw [aP, Set.image_eq_range]
  simpa using finrank_span_eq_card li
end GlobalTheory.Chamber.DampedCone
