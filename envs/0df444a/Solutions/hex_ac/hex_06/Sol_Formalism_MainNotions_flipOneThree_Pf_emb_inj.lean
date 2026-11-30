-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.emb_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:13:40.56715+00:00
-- url     : https://prove2.me/submissions/9076623d-88dc-4327-8187-962357c9250a

import Definitions.hex_c0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MapMDetUnit
import Definitions.hex_ad.hex_c9.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoUpperBoundSmallDepth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems
variable {p n' : ℕ} (R : RS p n') {k : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {w w' : Fin k → R.W} (h : (emb w : Fin k → R.Qq) = emb w') : w = w' := by
  funext i
  have h1 := congrFun h i
  haveI := R.std.1.frac_alt
  exact IsFractionRing.injective R.W R.Qq h1
end Formalism.MainNotions.flipOneThree.Pf
