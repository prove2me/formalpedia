-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.exists_Einv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:10:08.712483+00:00
-- url     : https://prove2.me/submissions/4250fd83-4fc1-4780-a0f6-4c1b433c9286

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_30.hex_eb.Thm_Formalism_MainNotions_BridgeCSB_continuous_Ex
import Theorems.hex_c5.hex_28.Thm_Formalism_MainNotions_BridgeCSB_Ex_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open MeasureTheory Matrix
open scoped ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution : ∃ E' : Mt k r → (Ix k r → ℝ), Measurable E' ∧ E' ∘ Ex = id :=
  (continuous_Ex.measurableEmbedding Ex_injective).exists_measurable_extend measurable_id fun _ => ⟨0⟩
end Formalism.MainNotions.BridgeCSB
