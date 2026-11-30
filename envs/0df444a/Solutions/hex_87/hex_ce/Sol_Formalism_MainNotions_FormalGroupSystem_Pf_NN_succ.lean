-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.NN_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:59:55.228373+00:00
-- url     : https://prove2.me/submissions/1615c200-22be-4126-9c40-9a80f2056d88

import Definitions.hex_24.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_CoupledSumOfEntries
import Definitions.hex_33.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_HkEsymmSmul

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (k1 t j : ℕ) : (NN k1 t (j + 1) : ℤ) = (NN k1 t j : ℤ) + ((t + 1 : ℕ) : ℤ) := by
  unfold NN
  push_cast
  ring
end Formalism.MainNotions.FormalGroupSystem.Pf
