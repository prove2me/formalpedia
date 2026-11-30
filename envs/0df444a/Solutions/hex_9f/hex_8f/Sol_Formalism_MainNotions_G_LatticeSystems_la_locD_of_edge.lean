-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.la_locD_of_edge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:18:09.848465+00:00
-- url     : https://prove2.me/submissions/37279883-d79e-4b44-b545-e9c8f727c2fb

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_cc.hex_93.Thm_Formalism_MainNotions_G_LatticeSystems_la_H_le_V
import Theorems.hex_76.hex_32.Thm_Formalism_MainNotions_G_LatticeSystems_la_reflexive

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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (h : RestLocEdge G v) : RestLocD G v :=
  fun Lv hLv => ⟨la_H_le_V G v Lv hLv, (h Lv hLv).1, (h Lv hLv).2, la_reflexive G v Lv hLv⟩
end Formalism.MainNotions.G.LatticeSystems
