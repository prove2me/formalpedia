-- Prove2me | solution 1 for Formalism.HN.frame_theorem_sharp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:29:59.451142+00:00
-- url     : https://prove2.me/submissions/93b430ed-e7d2-46a1-941d-a00500f198ba

import Definitions.hex_a6.hex_3e.Def_Formalism_HarderNarasimhan_StatementFrameF
import Definitions.hex_83.hex_22.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_FrameHermSharpB
import Definitions.hex_a9.hex_46.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_FrameLinearAlgebraFirst
import Definitions.hex_89.hex_04.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TheoremFSharp
import Theorems.hex_56.hex_12.Thm_Formalism_HN_theoremFSharp_of
import Theorems.hex_65.hex_3e.Thm_Formalism_HN_frame_linear_algebra_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField Finset Formalism.CorankShareLayerCake.FR
noncomputable section
open Formalism Formalism.HN
namespace Formalism.HN
theorem _root_.solution : TheoremFSharp := theoremFSharp_of frame_linear_algebra_first
end Formalism.HN
