-- Prove2me | solution 1 for GlobalTheory.FirstColumnCoord.meas_hL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:10:32.651591+00:00
-- url     : https://prove2.me/submissions/498428b6-2541-4d52-970b-8020c889eb7f

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_a3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCons
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdTwo
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGL
import Theorems.hex_2a.hex_e0.Thm_GlobalTheory_FirstColumnCoord_meas_mm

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
theorem _root_.solution (hm : Measurable s) {A : X → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ}
    (hA : ∀ a b, Measurable fun p => A p a b) (a b) : Measurable fun p => hL s (A p) a b :=
  meas_mm hm hA _ _
end GlobalTheory.FirstColumnCoord
