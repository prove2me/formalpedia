-- Prove2me | solution 2 for Formalism.MainNotions.G.LatticeSystems.latSys_base
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:00:58.776395+00:00
-- url     : https://prove2.me/submissions/7a134349-6b3c-43db-8106-0bba02c7d661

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
variable {p : ℕ}
theorem solution (G : GAtP p) (t : Fin G.P.nV → ℕ) : latSys G t (fun _ => Slot.base) = G.Mna := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
