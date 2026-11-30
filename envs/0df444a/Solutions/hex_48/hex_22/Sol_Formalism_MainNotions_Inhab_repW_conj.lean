-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.repW_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:25:44.841211+00:00
-- url     : https://prove2.me/submissions/1cbe8e73-8ebb-4271-9d52-a3c9441a4a3f

import Definitions.hex_74.hex_1b.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraVal
import Definitions.hex_42.hex_a8.Def_Formalism_SharpRestriction_InertJacobiLevels_ResCharConj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain IsLocalRing
variable (D : D7) (hLL0 : ∀ x : D.what₂.LL, x ∈ D.LL0)
namespace Formalism.MainNotions.Inhab
theorem _root_.solution (w : D.what₂.places.Pl) : repW D (D.what₂.places.conj w) = repW D w := by
  unfold repW
  congr 1
  funext v
  rw [D.what₂.places.conj_conj]
  exact propext or_comm
end Formalism.MainNotions.Inhab
