-- Prove2me | solution 1 for UpperTheory.V.KernelIndexFullLattice.rangeLe_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T02:07:25.321487+00:00
-- url     : https://prove2.me/submissions/aa105955-a1ca-4253-bb22-1bf1dc35401e

import Definitions.hex_d8.hex_b2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_AbsCompactAlt
import Definitions.hex_5c.hex_1d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_DenseHolds
import Definitions.hex_66.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_CmpForm
import Definitions.hex_0e.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_SplitEq
import Definitions.hex_1a.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsCuspidalOfConstantTermEqZero
import Definitions.hex_03.hex_da.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_L2Cusps_RangeLe
import Theorems.hex_f0.hex_57.Thm_GlobalTheory_CuspRep_CuspidalL2GL_mem_cuspCont
import Theorems.hex_73.hex_bc.Thm_GlobalTheory_Cusp_mem_cuspCont
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_85.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_apply_mul_centralSection_of_mem
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_56.hex_09.Thm_GroundTheory_Automorphic_UnitaryRep_IsInvariant_topologicalClosure
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous
import Theorems.hex_7a.hex_f0.Thm_UpperTheory_V_KernelIndexFullLattice_cmpForm_holds
import Theorems.hex_75.hex_56.Thm_UpperTheory_V_KernelIndexFullLattice_dense_holds
import Theorems.hex_03.hex_3f.Thm_UpperTheory_V_KernelIndexFullLattice_splitEq_holds
import Theorems.hex_92.hex_f4.Thm_UpperTheory_isCuspidal_of_constantTerm_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GlobalTheory.DiscSpec
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
namespace UpperTheory.V.KernelIndexFullLattice
theorem _root_.solution :
    UpperTheory.V.KernelIndexFullLattice.RangeLe := by
  intro E _ _ _ a μ _ μ₁ _ hp v
  have hv : v ∈ ((centralCuspForms E a).map (cuspVecL μ₁)).topologicalClosure := by
    rw [UpperTheory.V.KernelIndexFullLattice.dense_holds E a μ₁]; trivial
  have hcl : IsClosed (UpperTheory.V.KernelIndexFullLattice.cmp hp ⁻¹' (L2cusp μ : Set (L2 (latticeGL E a) μ))) :=
    (Submodule.isClosed_topologicalClosure _).preimage (UpperTheory.V.KernelIndexFullLattice.cmp hp).continuous
  refine closure_minimal ?_ hcl hv
  rintro _ ⟨φ, hφ, rfl⟩
  have hc : Continuous φ.1 := φ.2.1.continuous
  have hl : IsLeftInvariant φ.1 := φ.2.1.isLeftInvariant
  refine Submodule.le_topologicalClosure _ ⟨φ.1, mem_cuspCont.2 ⟨hc, fun γ g => hl γ g, fun t g => ?_,
    UpperTheory.isCuspidal_of_constantTerm_eq_zero E a φ.1 hl hc φ.2.2⟩, UpperTheory.V.KernelIndexFullLattice.cmpForm_holds E a μ μ₁ hp φ hφ⟩
  rw [splitCentre_comm, UpperTheory.V.KernelIndexFullLattice.splitEq_holds]
  exact apply_mul_centralSection_of_mem hφ _ _
end UpperTheory.V.KernelIndexFullLattice
