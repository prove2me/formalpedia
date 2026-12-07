-- Prove2me | solution 2 for PositivityTheory.RgBcC.RealD.multFor_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:55.278284+00:00
-- url     : https://prove2.me/submissions/40667776-280c-4e06-b97b-6617aa77a091

import Definitions.hex_6e.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_FirstSubSecondLeviFamily
import Definitions.hex_ca.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionActionHolds
import Definitions.hex_02.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MultForOf
import Theorems.hex_ac.hex_30.Thm_PositivityTheory_RgBcC_RealD_hc_decomposition_levi_holds
import Theorems.hex_37.hex_39.Thm_PositivityTheory_RgBcC_RealD_injective_decomposition_action_holds
import Theorems.hex_40.hex_6f.Thm_PositivityTheory_RgBcC_RealD_multiplicity_assembly_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
namespace PositivityTheory.RgBcC.RealD
theorem _root_.solution (hP : InvPick) (hLS : LevStab) (hLR : LevRel) (hSC : SemiCls) (hCC : CapCls) (h4 : LeviCommutantWordReduction)
    (h5 : CapelliProductsScalar) : MultFor :=
  multiplicity_assembly_holds hP injective_decomposition_action_holds.1 hc_decomposition_levi_holds injective_decomposition_action_holds.2.2 hLS hLR hSC hCC h4 h5
end PositivityTheory.RgBcC.RealD
