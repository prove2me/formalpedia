-- Prove2me | solution 1 for Formalism.MainNotions.Ext.delta_ne_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:17:02.878875+00:00
-- url     : https://prove2.me/submissions/c675e99f-29c2-4a8d-91c4-bf693ff3de39

import Definitions.hex_1e.hex_2e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_PhEvenOf
import Definitions.hex_a6.hex_70.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IdealLatticeHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Theorems.hex_83.hex_19.Thm_Formalism_MainNotions_Ext_idealLattice_holds
import Theorems.hex_39.hex_f8.Thm_P2M_Formalism_MainNotions_Ext_delta_ne__c0600b96aa8f


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
namespace Formalism.MainNotions.Ext
theorem _root_.solution (D : D7) (cc : Ideal (NumberField.RingOfIntegers D.host.K)) (hc : cc ≠ ⊥) (δ : ℂ)
    (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) : δ ≠ 0 :=
  delta_ne' idealLattice_holds D cc hc δ hδ
end Formalism.MainNotions.Ext
