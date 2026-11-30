-- Prove2me | solution 1 for GlobalTheory.OrbitTerm.measurable_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:52:58.35715+00:00
-- url     : https://prove2.me/submissions/aaeb7f98-c611-4d9d-9584-f96e3bf2d67e

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Theorems.hex_bf.hex_5a.Thm_GlobalTheory_OrbitTerm_measurable_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.OrbitTerm
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
namespace GlobalTheory.OrbitTerm
theorem _root_.solution (γ : MatInf E j) : Measurable fun g : MatInf E j => γ * g := by
  refine measurable_pi_lambda (X := fun _ : InfinitePlace E => Fin j → Fin j → ℂ) _ fun w =>
    measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => ?_
  show Measurable fun g : MatInf E j => ∑ c, γ w a c * g w c b
  exact Finset.measurable_sum _ fun c _ => (measurable_entry w c b).const_mul _
end GlobalTheory.OrbitTerm
