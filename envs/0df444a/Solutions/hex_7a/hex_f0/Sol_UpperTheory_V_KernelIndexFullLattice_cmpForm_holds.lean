-- Prove2me | solution 1 for UpperTheory.V.KernelIndexFullLattice.cmpForm_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T00:53:34.31365+00:00
-- url     : https://prove2.me/submissions/2f460002-0d20-4e1a-a202-152e91d3c19d

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_22.hex_34.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_LiftCmp
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_CmpForm
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_85.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_apply_mul_centralSection_of_mem
import Theorems.hex_ad.hex_dc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coeFn_cuspToL2
import Theorems.hex_08.hex_ce.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_retractOne
import Theorems.hex_df.hex_9d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_toLp_cuspVecL
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_92.hex_05.Thm_UpperTheory_V_KernelIndexFullLattice_liftCmp_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.AutomorphicL2Unitary
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
namespace UpperTheory.V.KernelIndexFullLattice
theorem _root_.solution :
    UpperTheory.V.KernelIndexFullLattice.CmpForm := by
  intro E _ _ _ a μ _ μ₁ _ hp φ hφ
  have h := UpperTheory.V.KernelIndexFullLattice.liftCmp_holds E a μ μ₁ hp (cuspVecL μ₁ φ) (cuspQuot φ.2.1.isLeftInvariant)
    (by rw [toLp_cuspVecL]; exact coeFn_cuspToL2 μ₁ φ)
  refine h.trans (Filter.Eventually.of_forall fun g => ?_)
  show cuspQuot φ.2.1.isLeftInvariant (RightCosetSpace.mk _ (retractOne g)) = φ.1 g
  rw [cuspQuot_mk, coe_retractOne, ← map_inv]
  exact apply_mul_centralSection_of_mem hφ _ _
end UpperTheory.V.KernelIndexFullLattice
