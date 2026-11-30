-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_dec_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:16:16.940065+00:00
-- url     : https://prove2.me/submissions/5d5546dd-4b93-4198-958e-93e029009b69

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Theorems.hex_13.hex_29.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_add
import Theorems.hex_f8.hex_f7.Thm_Formalism_MainNotions_G_GLWeightTheory_padicGe_add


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
theorem _root_.solution {p : ℕ} [Fact p.Prime] {θ s : ℝ} {f g : ℕ → ℚ} (hf : Dec p θ s f) (hg : Dec p θ s g) :
    Dec p θ s (f + g) := fun j => by rw [mah_add]; exact padicGe_add (hf j) (hg j)
end Formalism.MainNotions.G.GLWeightTheory
