-- Prove2me | solution 1 for KStar.Consta.Params.Unif.of_eventually_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:34.019525+00:00
-- url     : https://prove2.me/submissions/690bb185-fd6d-46b4-b6b0-cce35f4f1f7c

import Mathlib
import Definitions.hex_a8.hex_ab.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_UniformIffAboveThreshold
import Theorems.hex_10.hex_c6.Thm_KStar_Consta_Params_Unif_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Set
open KStar KStar.Consta
open KStar.Consta.Params
variable (P : Params)
namespace KStar.Consta.Params
namespace Unif
theorem _root_.solution {P : Params} {p : ℝ → Prop} (hp : ∀ᶠ X in atTop, p X) :
    P.Unif fun X _ => p X :=
  hp.mono fun _ hX _ _ => hX
end Unif
end KStar.Consta.Params
