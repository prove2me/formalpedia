-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.local_smooth_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:44:25.725192+00:00
-- url     : https://prove2.me/submissions/defb82d7-15c7-4952-8076-48f0b2946a86

import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Definitions.hex_28.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedLocSec
import Theorems.hex_f5.hex_e4.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_locSec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : NFRadRedS.LocSec := by
  exact NFRadRedLocSec.locSec
end Formalism.FourierDecayAlt.P
