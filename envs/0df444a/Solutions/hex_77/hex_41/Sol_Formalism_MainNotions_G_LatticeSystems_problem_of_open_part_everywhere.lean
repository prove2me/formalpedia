-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.problem_of_open_part_everywhere
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:14:09.414768+00:00
-- url     : https://prove2.me/submissions/400a43ff-1b7d-4013-b338-a059d37a4c6e

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_a9.hex_12.Thm_Formalism_MainNotions_G_LatticeSystems_instance_of_open_part
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem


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
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (D : Formalism.BasicNotions.D7)
    (h : ∀ (u : D.what₂.Word) (w : D.what₂.places.Pl)
      (hh : Formalism.BasicNotions.GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)), RemainingCountingStatement (D.gat u w hh)) : IntegralityFromMetric D :=
  fun u w hh hA => instance_of_open_part D _ hA (h u w hh)
end Formalism.MainNotions.G.LatticeSystems
