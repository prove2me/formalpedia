-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.instance_of_edges_and_lemma_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:58:55.322448+00:00
-- url     : https://prove2.me/submissions/17dbbbe0-44f3-4959-8f6d-8c68139737d2

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_f0.hex_73.Thm_Formalism_MainNotions_G_LatticeSystems_open_part_of_edge_inclusions
import Theorems.hex_a9.hex_12.Thm_Formalism_MainNotions_G_LatticeSystems_instance_of_open_part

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
theorem _root_.solution (D : Formalism.BasicNotions.D7) (G : GAtP p) (hA : admitted D G) (hE : ∀ v, RestLocEdge G v)
    (hJ : RestJAll G) : Conclusion1 D G :=
  instance_of_open_part D G hA (open_part_of_edge_inclusions G hE hJ)
end Formalism.MainNotions.G.LatticeSystems
