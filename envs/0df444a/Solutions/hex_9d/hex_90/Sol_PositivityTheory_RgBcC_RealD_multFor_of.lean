-- Prove2me | solution 1 for PositivityTheory.RgBcC.RealD.multFor_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:45:05.525287+00:00
-- url     : https://prove2.me/submissions/e7080ad7-4980-4f83-8580-61f4579d95bb

import Definitions.hex_6e.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_FirstSubSecondLeviFamily
import Definitions.hex_ca.hex_42.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionActionHolds
import Definitions.hex_02.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MultForOf
import Theorems.hex_c5.hex_f3.Thm_GlobalTheory_T_action_unipotent_radical_real
import Theorems.hex_b8.hex_e4.Thm_GlobalTheory_T_boundary_square_levi_real
import Theorems.hex_b9.hex_e6.Thm_GlobalTheory_T_harish_chandra_decomposition_levi
import Theorems.hex_f0.hex_88.Thm_GlobalTheory_T_injective_restriction_of_bdsq_vanish
import Theorems.hex_c9.hex_eb.Thm_GlobalTheory_T_injective_unipotent_of_restriction
import Theorems.hex_37.hex_41.Thm_GlobalTheory_T_vanishing_kernel_levi_real
import Theorems.hex_ac.hex_30.Thm_PositivityTheory_RgBcC_RealD_hc_decomposition_levi_holds
import Theorems.hex_60.hex_7a.Thm_PositivityTheory_RgBcC_RealD_hcdecL_of
import Theorems.hex_2d.hex_16.Thm_PositivityTheory_RgBcC_RealD_injective_decomposition_action_of
import Theorems.hex_40.hex_6f.Thm_PositivityTheory_RgBcC_RealD_multiplicity_assembly_holds
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
namespace PositivityTheory.RgBcC.RealD
theorem injective_decomposition_action_holds : InjectiveDecompositionAction :=
  injective_decomposition_action_of GlobalTheory.T.boundary_square_levi_real GlobalTheory.T.vanishing_kernel_levi_real GlobalTheory.T.injective_restriction_of_bdsq_vanish GlobalTheory.T.injective_unipotent_of_restriction (hcdecL_of GlobalTheory.T.harish_chandra_decomposition_levi) GlobalTheory.T.action_unipotent_radical_real
end PositivityTheory.RgBcC.RealD
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
theorem solution (hP : InvPick) (hLS : LevStab) (hLR : LevRel) (hSC : SemiCls) (hCC : CapCls) (h4 : LeviCommutantWordReduction)
    (h5 : CapelliProductsScalar) : MultFor := by
  exact multiplicity_assembly_holds hP injective_decomposition_action_holds.1 hc_decomposition_levi_holds injective_decomposition_action_holds.2.2 hLS hLR hSC hCC h4 h5
