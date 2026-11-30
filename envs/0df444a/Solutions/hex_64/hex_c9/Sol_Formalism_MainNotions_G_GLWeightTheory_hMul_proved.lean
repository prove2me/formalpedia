-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.hMul_proved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:54:35.072044+00:00
-- url     : https://prove2.me/submissions/f7a0e198-b09d-44e4-9b4a-b5c5d7c5ba0c

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Theorems.hex_a5.hex_e5.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_dec_mul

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution {p : ℕ} (hp : p.Prime) : HMul p := by
  intro θ s s' f g hθ hf hg
  have := Fact.mk hp
  exact mah_dec_mul hθ hf hg
end Formalism.MainNotions.G.GLWeightTheory
