-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafAWCutTw.loc_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T14:04:32.166166+00:00
-- url     : https://prove2.me/submissions/6e8ffacb-4846-48ad-a98d-f978ebc29061

import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_f3.hex_30.Def_Development_EtaleCohomology_TateTwists_EtaleTorsionCohomologyLocalizationBasic
import Definitions.hex_b9.hex_c7.Def_Development_EtaleCohomology_TateTwists_EtaleSheafLocalizationPropertiesOfComponents
import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
import Definitions.hex_9b.hex_bf.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyKummerRootsOfUnitsOfInvertibleOrder
import Definitions.hex_9c.hex_8e.Def_Development_EtaleCohomology_TateTwists_TwFGenInjPf
import Definitions.hex_4d.hex_fa.Def_Development_EtaleCohomology_TateTwists_EtaleKInjectiveExtensionAlongQuasiIsoFromSingle
import Definitions.hex_51.hex_83.Def_Development_EtaleCohomology_CohomologicalPurity_LeafAWCutTw
import Theorems.hex_f0.hex_70.Thm_LateralTheory_Fin_EtaleLocalPropertyBasicClosure_intersectionNumber_baseChange
import Theorems.hex_0f.hex_92.Thm_LateralTheory_Fin_EtaleSheafificationSectionsLocallyFromPresheaf_intersectionNumber_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleFoundations
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafAWCutTw
namespace LateralTheory.CohomologicalPurity.LeafAWCutTw
theorem _root_.solution (q : ℕ) (i : ℤ) (U : Scheme.{0}) (y : Sec (tw q i) U) :
    Loc U fun V g => ∃ x : (twF q i).obj Γ(V, ⊤), ofRings.sec (twF q i) V x = Sec.res g y :=
  (LateralTheory.Fin.EtaleSheafificationSectionsLocallyFromPresheaf.intersectionNumber_baseChange (ZMod q) (Scheme.Γ ⋙ twF q i)).1 U y
end LateralTheory.CohomologicalPurity.LeafAWCutTw
