-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.open_part_of_lemma_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:58:51.607452+00:00
-- url     : https://prove2.me/submissions/cdb500db-b983-4133-8ca2-2190c45cf560

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_b0.hex_f2.Thm_Formalism_MainNotions_G_LatticeSystems_open_part_of_local_and_lemma_J
import Theorems.hex_63.hex_d8.Thm_Formalism_MainNotions_G_LatticeSystems_restLocD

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
theorem _root_.solution (G : GAtP p) (hJ : RestJAll G) : RemainingCountingStatement G := open_part_of_local_and_lemma_J G (restLocD G) hJ
end Formalism.MainNotions.G.LatticeSystems
