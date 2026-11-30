-- Prove2me | solution 1 for GlobalTheory.LeviAlgebra.trace_of_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:02:05.490599+00:00
-- url     : https://prove2.me/submissions/a3427140-df2b-4d55-b3e2-55aab7e1e946

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_13.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAlgebraIsotropicFlagSelfAdjointLevi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.LeviAlgebra
variable {n : ℕ}
namespace GlobalTheory.LeviAlgebra
theorem _root_.solution (P : Matrix (Fin n) (Fin n) ℂ) (W : Submodule ℂ (Fin n → ℂ))
    (h1 : ∀ y, P *ᵥ y ∈ W) (h2 : ∀ y ∈ W, P *ᵥ y = y) : P.trace = Module.finrank ℂ W := by
  have hp : LinearMap.IsProj W (Matrix.toLin' P) := ⟨fun y => h1 y, fun y hy => h2 y hy⟩
  rw [← hp.trace, Matrix.trace_toLin'_eq]
end GlobalTheory.LeviAlgebra
