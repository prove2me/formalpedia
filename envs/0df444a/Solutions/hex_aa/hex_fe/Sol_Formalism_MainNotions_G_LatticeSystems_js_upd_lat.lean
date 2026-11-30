-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.js_upd_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:34:10.23715+00:00
-- url     : https://prove2.me/submissions/d1cf2c84-7952-46ae-bae3-2e9cec6bbb3e

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_d1.hex_f2.Thm_Formalism_MainNotions_G_LatticeSystems_js_upd_self
import Theorems.hex_ce.hex_bd.Thm_Formalism_MainNotions_G_LatticeSystems_js_upd_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (L : G.P.Tup) (hL : G.P.IsLatTup L) (v : Fin G.P.nV) (A : Lat G v)
    (hA : IsLattice (G.P.W v) A) : G.P.IsLatTup (upd G L v A) := by
  intro u
  by_cases huv : u = v
  · subst huv
    rw [js_upd_self]
    exact hA
  · rw [js_upd_ne G L v A u huv]
    exact hL u
end Formalism.MainNotions.G.LatticeSystems
