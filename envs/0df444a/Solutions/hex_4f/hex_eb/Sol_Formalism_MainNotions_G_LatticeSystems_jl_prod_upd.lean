-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jl_prod_upd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:40:57.668057+00:00
-- url     : https://prove2.me/submissions/a63ddc59-40ae-4bd7-96c8-59226a023984

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems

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
open Pointwise
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (f : ∀ u, Pol G u) (y : Pol G v) :
    ∏ u, G.P.vEmb u (Function.update f v y u) =
      G.P.vEmb v y * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (f u) := by
  have h1 : (fun u => G.P.vEmb u (Function.update f v y u)) =
      Function.update (fun u => G.P.vEmb u (f u)) v (G.P.vEmb v y) := by
    funext u
    exact Function.apply_update (fun u => G.P.vEmb u) f v y u
  calc ∏ u, G.P.vEmb u (Function.update f v y u)
      = ∏ u, Function.update (fun u => G.P.vEmb u (f u)) v (G.P.vEmb v y) u := by rw [← h1]
    _ = _ := Finset.prod_update_of_mem (Finset.mem_univ v) _ _
end Formalism.MainNotions.G.LatticeSystems
