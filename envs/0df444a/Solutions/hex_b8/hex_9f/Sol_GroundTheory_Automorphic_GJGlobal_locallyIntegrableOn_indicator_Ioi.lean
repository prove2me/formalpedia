-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.locallyIntegrableOn_indicator_Ioi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:37:16.971278+00:00
-- url     : https://prove2.me/submissions/9a49f0cd-ceda-45c3-8014-d480ee94f8e8

import Mathlib
import Definitions.hex_e1.hex_59.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalEntire

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Asymptotics Complex
open scoped Topology
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJGlobal
variable {J J' : ℝ → ℂ}
namespace GroundTheory.Automorphic.GJGlobal
theorem _root_.solution (hJ : ContinuousOn J (Ioi 0)) :
    LocallyIntegrableOn ((Ioi (1 : ℝ)).indicator J) (Ioi 0) := by
  rw [locallyIntegrableOn_iff (isOpen_Ioi.isLocallyClosed)]
  intro k hk hkc
  exact ((hJ.mono hk).integrableOn_compact hkc).indicator measurableSet_Ioi
end GroundTheory.Automorphic.GJGlobal
