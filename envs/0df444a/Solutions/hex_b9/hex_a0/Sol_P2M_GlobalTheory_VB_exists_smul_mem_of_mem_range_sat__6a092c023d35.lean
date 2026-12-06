-- Prove2me | solution 1 for P2M_GlobalTheory_VB_exists_smul_mem_of_mem_range_sat__6a092c023d35
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:07:45.341257+00:00
-- url     : https://prove2.me/submissions/8b8049f0-7171-4559-8fa2-40ad6d1c4a74

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_d4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalks
import Definitions.hex_be.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalIdealRingStalk
import Definitions.hex_92.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SaturatedCokernelVectorBundle
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_2a.hex_80.Thm_GlobalTheory_VB_Sub_incl_app_mem
import Theorems.hex_f3.hex_c2.Thm_GlobalTheory_VB_mem_satSub_iff
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.Twist (resM germ_resM)
open GlobalTheory.QCoh (stalkLinear)
open GlobalTheory GlobalTheory.VB
variable {X : Scheme.{0}} [IsIntegral X] {F G : X.Modules}
namespace GlobalTheory.VB
theorem _root_.solution (i : G ⟶ F) [F.IsQuasicoherent] [G.IsQuasicoherent]
    (x : X) {m : (F.presheaf.stalk x :)} (hm : m ∈ Set.range (stalkLinear (satι i) x)) :
    ∃ a : X.presheaf.stalk x, a ≠ 0 ∧ ∃ n, stalkLinear i x n = a • m := by
  obtain ⟨t, rfl⟩ := hm
  obtain ⟨V, hV, s, rfl⟩ := (sat i).presheaf.exists_germ_eq t
  obtain ⟨U, hU, hxU, hle⟩ := QCoh.exists_affine_mem_le x hV
  rw [← germ_resM hle hxU, QCoh.stalkLinear_germ]
  obtain ⟨a, ha, u, hu⟩ := (mem_satSub_iff i hU (genericPoint_mem hxU)).1
    ((satSub i).incl_app_mem (resM (sat i) hle s))
  refine ⟨X.presheaf.germ U x hxU a, fun h => ha (germ_injective_of_isIntegral X x hxU
    (h.trans (map_zero _).symm)), G.presheaf.germ U x hxU u, ?_⟩
  rw [QCoh.stalkLinear_germ, hu, QCoh.germ_smul]
  rfl
end GlobalTheory.VB
