-- Prove2me | solution 1 for Formalism.L2.G.ServT.servF_of_servT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:11:17.163737+00:00
-- url     : https://prove2.me/submissions/fcde3b90-725e-4ff3-a693-aade58f9d916

import Definitions.hex_35.hex_7d.Def_Formalism_LocalToGlobal_ThresholdSelection
import Definitions.hex_e1.hex_0d.Def_Formalism_SharpRestriction_SmoothDesignExistence_SumOverPrimesHypotheses
import Definitions.hex_56.hex_0c.Def_Formalism_LocalToGlobal_GroupLattices_ServiceOfTiedSelection
import Theorems.hex_f6.hex_54.Thm_Formalism_L2_G_ServT_service_of_tied_selection
import Theorems.hex_7e.hex_a3.Thm_Formalism_MainNotions_Pk_sum_over_primes_service


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.ServT
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.L2
namespace Formalism.L2.G.ServT
theorem _root_.solution {𝒞 : FamClass} (sel : TSel 𝒞) (hD : Closed 𝒞 fun Fm _ => DGamSize Fm) (h : ServT 𝒞 sel) :
    Closed 𝒞 fun Fm _ => WeilJacquetShalikaLaw.ServF Fm :=
  sum_over_primes_service 𝒞 hD (service_of_tied_selection sel h)
end Formalism.L2.G.ServT
