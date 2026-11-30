-- Prove2me | solution 1 for GlobalTheory.FirstColumnCoord.measurable_matrix_of_section_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:49:09.976853+00:00
-- url     : https://prove2.me/submissions/cde91013-a474-4b04-85f1-45f1ffdff761

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_a3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCons
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdTwo
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
noncomputable section
open GlobalTheory GlobalTheory.FirstColumnCoord
variable {k : ℕ}
variable (s : (Fin (k + 1) → ℂ) → Fin (k + 1) → Fin (k + 1) → ℂ)
variable {s} (hs : ∀ x, x ≠ 0 → (Matrix.of (s x)).det = 1 ∧ ∀ a, s x a 0 = x a)
variable {X : Type} [MeasurableSpace X]
namespace GlobalTheory.FirstColumnCoord
theorem _root_.solution (hm : Measurable s) {v : X → Fin (k + 1) → ℂ} (hv : Measurable v) (a b) :
    Measurable fun p => Matrix.of (s (v p)) a b :=
  (measurable_pi_apply b).comp ((measurable_pi_apply a).comp (hm.comp hv))
end GlobalTheory.FirstColumnCoord
