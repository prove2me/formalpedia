-- Prove2me | solution 1 for Formalism.BasicNotions.FvalP_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:33:17.654484+00:00
-- url     : https://prove2.me/submissions/1945f08b-9cf1-4376-b0e3-d42f9190e006

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators
variable {D : D7} (L : SizeData₂ D) (j : ℕ) {p : ℕ}
namespace Formalism.BasicNotions
theorem _root_.solution (hg : p ∉ L.gTypes) (hd : D.host.cls p = PrimeClass.ramD) : FvalP L j p = FRamD D j := by
  unfold FvalP
  rw [if_neg hg, if_pos hd]
end Formalism.BasicNotions
