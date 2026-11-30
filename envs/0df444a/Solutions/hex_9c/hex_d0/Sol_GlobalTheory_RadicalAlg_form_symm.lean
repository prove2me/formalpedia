-- Prove2me | solution 1 for GlobalTheory.RadicalAlg.form_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:34:52.769959+00:00
-- url     : https://prove2.me/submissions/e6dfd4fb-6c9a-48ef-a274-ae52e668a755

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.RadicalAlg
open Formalism.REAL
variable {n : ℕ} (ε : Fin n → Bool)
namespace GlobalTheory.RadicalAlg
theorem _root_.solution (x y : Fin n → ℂ) : star y ⬝ᵥ (Jm ε *ᵥ x) = star (star x ⬝ᵥ (Jm ε *ᵥ y)) := by
  rw [star_dotProduct, star_mulVec, Jm_conjTranspose, dotProduct_mulVec]
end GlobalTheory.RadicalAlg
