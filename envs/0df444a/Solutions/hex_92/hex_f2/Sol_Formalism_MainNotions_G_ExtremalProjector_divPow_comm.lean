-- Prove2me | solution 1 for Formalism.MainNotions.G.ExtremalProjector.divPow_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:18:31.273768+00:00
-- url     : https://prove2.me/submissions/a19c8477-a3de-4a6b-80b0-b2688bda3b9e

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_51.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPairOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
namespace Formalism.MainNotions.G.ExtremalProjector
theorem _root_.solution {E : GLOps n K V} {a b c d : Fin n} (h : Commute (E a b) (E c d)) (j k : ℕ) :
    Commute (divPowE E a b j) (divPowE E c d k) := by
  unfold divPowE
  exact ((h.pow_pow j k).smul_left _).smul_right _
end Formalism.MainNotions.G.ExtremalProjector
