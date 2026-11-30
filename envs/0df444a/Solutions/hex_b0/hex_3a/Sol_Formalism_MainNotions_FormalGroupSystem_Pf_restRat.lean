-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.restRat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:43:55.994416+00:00
-- url     : https://prove2.me/submissions/010f42b4-aa8f-40c3-bce2-85c1d9b584c3

import Definitions.hex_51.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_AuxUOfFirstTheoremPlaceBound
import Definitions.hex_59.hex_b6.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TsumRatTail
import Theorems.hex_30.hex_00.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_gA_rat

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
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution {p : ℕ} [Fact p.Prime] (X : Sys p) : RatCondition X := by
  intro v j
  have h := X.std v
  exact gA_rat p X.t (by have := h.five_le; omega) (by have := h.two_le; omega) _ _ _ j
end Formalism.MainNotions.FormalGroupSystem.Pf
