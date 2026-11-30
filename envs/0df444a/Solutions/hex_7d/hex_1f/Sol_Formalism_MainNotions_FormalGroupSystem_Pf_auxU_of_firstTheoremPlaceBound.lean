-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.auxU_of_firstTheoremPlaceBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:00:14.737332+00:00
-- url     : https://prove2.me/submissions/b7143738-967d-4853-8651-cdc9c1bb5854

import Definitions.hex_a6.hex_f0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RamifiedLatticeOfChainEstimates
import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Y : Pend X)
variable {X Y}
variable (X Y)
variable {X Y}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : EntryBoundOfHypotheses X Y D) (hA : admitted D X Y) : VolumeRatio₂ D X Y := h hA
end Formalism.MainNotions.FormalGroupSystem.Pf
