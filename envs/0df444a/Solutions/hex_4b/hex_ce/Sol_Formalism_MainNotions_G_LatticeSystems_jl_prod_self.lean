-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jl_prod_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:37:02.759417+00:00
-- url     : https://prove2.me/submissions/1079f645-242f-417c-988e-caf5241b230c

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_4f.hex_eb.Thm_Formalism_MainNotions_G_LatticeSystems_jl_prod_upd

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
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (f : ∀ u, Pol G u) :
    ∏ u, G.P.vEmb u (f u) = G.P.vEmb v (f v) * ∏ u ∈ Finset.univ \ {v}, G.P.vEmb u (f u) := by
  have := jl_prod_upd G v f (f v)
  rw [Function.update_eq_self] at this
  exact this
end Formalism.MainNotions.G.LatticeSystems
