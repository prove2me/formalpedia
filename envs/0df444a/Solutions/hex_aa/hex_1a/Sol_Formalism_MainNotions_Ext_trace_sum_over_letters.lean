-- Prove2me | solution 1 for Formalism.MainNotions.Ext.trace_sum_over_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:32.028905+00:00
-- url     : https://prove2.me/submissions/d32e1894-e6b1-4634-b270-7a7fc5ba1e3a

import Definitions.hex_7d.hex_99.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TraceSum
import Definitions.hex_ca.hex_ed.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_InducedCmType
import Definitions.hex_de.hex_42.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LemmaTwoThreeOfSiegelBound
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_e5.hex_2e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EmbeddingPermutesLetters
import Theorems.hex_0a.hex_18.Thm_Formalism_MainNotions_Ext_embT_injective
import Theorems.hex_dc.hex_7f.Thm_Formalism_MainNotions_Ext_card_Tau_eq
import Theorems.hex_ac.hex_ae.Thm_Formalism_MainNotions_GL3Theta_induced_cm_type


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution (H : TraceSum) (D : D7) : StandardLatticesGL3.TraceMapNormalisation D :=
  H D.host.E D.host.K D.host.φ₀ D.what₂.Tau (embT D) (embT_injective D) (GL3Theta.induced_cm_type D) (card_Tau_eq D)
end Formalism.MainNotions.Ext
