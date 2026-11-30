-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.nonvanishing_bessel_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:56:17.271541+00:00
-- url     : https://prove2.me/submissions/76ba84fb-3b1a-4732-a91e-66c25eeafe65

import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_93.hex_39.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_NonvanishingBesselPeriod
import Theorems.hex_f1.hex_9f.Thm_Formalism_MainNotions_BridgeCSchur_fdeg_of_DS


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice
namespace Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : Formalism.BasicNotions.D7) : NonvanishingBesselPeriod D :=
  fun _ _ lam _ _ _ _ _ σ h => Formalism.MainNotions.BridgeCSchur.fdeg_of_DS lam σ h
end Formalism.MainNotions.StandardLattice
