-- Prove2me | solution 1 for GlobalTheory.GaugeSubLoc.isClosed_algSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:33:32.411989+00:00
-- url     : https://prove2.me/submissions/0ef9ebce-7633-4d50-b682-ab7bc6c08c1c

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_ea.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLimitOfChart
import Definitions.hex_13.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InvSubOneMem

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
open GlobalTheory GlobalTheory.GaugeSubLoc
variable {n : ℕ} {ε : Fin n → Bool}
namespace GlobalTheory.GaugeSubLoc
theorem _root_.solution (A : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hA : ∀ X ∈ A, ∀ Y ∈ A, X * Y ∈ A) : IsClosed (algSub ε A hA : Set (Formalism.REAL.UJ ε)) := by
  have hc : Continuous (fun g : Formalism.REAL.UJ ε => uMat g - 1) :=
    (Units.continuous_val.comp continuous_subtype_val).sub continuous_const
  exact A.closed_of_finiteDimensional.preimage hc
end GlobalTheory.GaugeSubLoc
