-- Prove2me | solution 1 for GlobalTheory.T.measurePreserving_add_of_triangular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:28:07.944171+00:00
-- url     : https://prove2.me/submissions/20fd4e86-4938-4511-88c0-606513cd93cd

import Mathlib
import Definitions.hex_5e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingTriangularShear
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
import Definitions.hex_b0.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingTriangularShearStatement
import Theorems.hex_6a.hex_cc.Thm_GlobalTheory_measurePreserving_triangular_shear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (d : ℕ) (deg : Fin d → ℕ) (f : (Fin d → ℝ) → (Fin d → ℝ)), Measurable f → (∀ x y i, (∀ k, deg k < deg i → x k = y k) → f x i = f y i) → MeasurePreserving (fun x => x + f x) (volume : Measure (Fin d → ℝ)) volume := by
  first | exact @GlobalTheory.measurePreserving_triangular_shear | exact GlobalTheory.measurePreserving_triangular_shear | (intros; apply GlobalTheory.measurePreserving_triangular_shear <;> assumption)
end _root_.GlobalTheory.T
