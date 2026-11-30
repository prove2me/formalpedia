-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_dec_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:46:40.572223+00:00
-- url     : https://prove2.me/submissions/af9a6cdb-5149-4aec-8bf6-a4cbdee79f0e

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Theorems.hex_94.hex_6e.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_neg
import Theorems.hex_c0.hex_f6.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_neg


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
theorem _root_.solution {p : ℕ} {θ s : ℝ} {f : ℕ → ℚ} (hf : Dec p θ s f) : Dec p θ s (-f) :=
  fun j => by rw [mah_neg]; exact padicGe_neg (hf j)
end Formalism.MainNotions.G.GLWeightTheory
