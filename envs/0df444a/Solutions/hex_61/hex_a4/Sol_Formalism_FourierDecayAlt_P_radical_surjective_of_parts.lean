-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.radical_surjective_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T08:29:57.356219+00:00
-- url     : https://prove2.me/submissions/e704c8b7-7c0d-4af6-8def-0a37c01ed352

import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_90.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedS
import Theorems.hex_bb.hex_58.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_radRedSurj_of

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
theorem _root_.solution : NFRadRedS.LocSec → NFRadRedS.RepSmooth → Formalism.FourierDecayAlt.NF.RadRedSurj :=
  fun hL hR => NFRadRedS.radRedSurj_of hL hR
end Formalism.FourierDecayAlt.P
