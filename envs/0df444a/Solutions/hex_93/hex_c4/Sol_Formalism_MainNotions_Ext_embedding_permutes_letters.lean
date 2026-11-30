-- Prove2me | solution 1 for Formalism.MainNotions.Ext.embedding_permutes_letters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:10:21.829267+00:00
-- url     : https://prove2.me/submissions/658f05b0-1069-4a7d-9228-e555f0ea05c0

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
theorem _root_.solution (H : PermEmb) (D : D7) : StandardLatticesGL3.EmbeddingPermutesTypes D :=
  fun M ρ hK hM => H D.host.E D.host.K D.host.φ₀ D.what₂.Tau (embT D) (embT_injective D) (GL3Theta.induced_cm_type D)
    (card_Tau_eq D) M ρ hK hM
end Formalism.MainNotions.Ext
