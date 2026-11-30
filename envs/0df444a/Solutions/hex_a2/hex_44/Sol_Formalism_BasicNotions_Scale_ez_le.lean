-- Prove2me | solution 1 for Formalism.BasicNotions.Scale.ez_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:24:09.041375+00:00
-- url     : https://prove2.me/submissions/124c447f-a5ac-467d-a59f-5d5dd33159eb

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
theorem _root_.solution : s.ez ≤ s.eps := div_le_self s.eps_pos.le s.one_le_J
end Formalism.BasicNotions.Scale
