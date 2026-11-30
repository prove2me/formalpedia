-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.eO_zero_of_vpK_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:11:20.556836+00:00
-- url     : https://prove2.me/submissions/b03ead26-2ebd-43a9-9a9b-42cae8f35414

import Definitions.hex_16.hex_b3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_PlaceB
import Definitions.hex_cb.hex_d1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_DescentCore
import Definitions.hex_cb.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ValuationBoundAdd
import Theorems.hex_43.hex_60.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_pK_ne
import Theorems.hex_76.hex_1e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_p_eq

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
variable {p : ℕ} [Fact p.Prime] {X : Sys p} (Y : Pend X)
include Y
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (h0 : vpK X = 0) : X.eO = 0 := by
  obtain ⟨u, -, -, hu0, hu⟩ := p_eq (X := X)
  by_contra hne
  rw [h0, zero_pow hne] at hu
  exact mul_ne_zero (pK_ne Y) hu0 hu
end Formalism.MainNotions.FormalGroupSystem.Pf
