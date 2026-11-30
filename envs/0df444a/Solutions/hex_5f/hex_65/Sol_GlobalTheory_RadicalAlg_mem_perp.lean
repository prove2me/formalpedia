-- Prove2me | solution 1 for GlobalTheory.RadicalAlg.mem_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:27:39.09179+00:00
-- url     : https://prove2.me/submissions/f878737f-c9c1-47dd-876e-ba5c04c3991b

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_f2.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqSumEqSumSqAddTwoMulSumLt
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi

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
theorem _root_.solution {U : Submodule ℂ (Fin n → ℂ)} {y : Fin n → ℂ} :
    y ∈ perp ε U ↔ ∀ x ∈ U, star x ⬝ᵥ (Jm ε *ᵥ y) = 0 := Iff.rfl
end GlobalTheory.RadicalAlg
