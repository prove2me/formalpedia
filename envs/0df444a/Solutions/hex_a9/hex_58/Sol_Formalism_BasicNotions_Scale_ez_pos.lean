-- Prove2me | solution 1 for Formalism.BasicNotions.Scale.ez_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:56:00.633165+00:00
-- url     : https://prove2.me/submissions/9b4366df-fda6-48e2-9d12-c76fce197890

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218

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
open NumberField IsDedekindDomain
open Formalism.BasicNotions.Scale
variable (s : Scale)
namespace Formalism.BasicNotions.Scale
theorem _root_.solution : 0 < s.ez := div_pos s.eps_pos (lt_of_lt_of_le one_pos s.one_le_J)
end Formalism.BasicNotions.Scale
