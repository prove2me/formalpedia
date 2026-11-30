-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.mah_dec_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:43:24.427152+00:00
-- url     : https://prove2.me/submissions/128dc9cf-040d-46e3-83f9-45c6d831a8cf

import Definitions.hex_a9.hex_9b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_PadicGeMulNat
import Definitions.hex_d0.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_MahPadicGeOfDvd
import Theorems.hex_6a.hex_dc.Thm_Formalism_MainNotions_G_GLWeightTheory_mah_prodLe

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
theorem _root_.solution {p : ℕ} [Fact p.Prime] {θ s s' : ℝ} {f g : ℕ → ℚ} (hθ : 0 ≤ θ)
    (hf : Dec p θ s f) (hg : Dec p θ s' g) : Dec p θ (s + s') (f * g) :=
  fun N => mah_prodLe hθ N s s' f g (fun j _ => hf j) (fun j _ => hg j)
end Formalism.MainNotions.G.GLWeightTheory
