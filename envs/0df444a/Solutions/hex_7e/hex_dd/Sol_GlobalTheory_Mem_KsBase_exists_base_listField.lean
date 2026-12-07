-- Prove2me | solution 1 for GlobalTheory.Mem.KsBase.exists_base_listField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:53:18.848153+00:00
-- url     : https://prove2.me/submissions/f5d36592-24bc-4ffc-b4b7-959ba8e368ee

import Mathlib
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HostPins
import Definitions.hex_4a.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PointPropertyEqSizeFree
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_0c.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassNumberDvdHstar
import Definitions.hex_ab.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CmTypeNormGeneratorOfKummerFieldLeStatement
import Definitions.hex_02.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayFieldLeAndExistsBase
import Theorems.hex_a4.hex_5e.Thm_GlobalTheory_Mem_KsBase_span_eq_of_isPrincipal
import Theorems.hex_23.hex_b7.Thm_GlobalTheory_Mem_KsBase_exists_base_of_contents
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_3e.hex_8d.Thm_GlobalTheory_Mem_FieldsEx_finite_Om
import Theorems.hex_6a.hex_40.Thm_GlobalTheory_Mem_FieldsEx_host_cplx
import Theorems.hex_db.hex_0b.Thm_GlobalTheory_Mem_FieldsEx_listField_le_Om
import Theorems.hex_18.hex_75.Thm_GlobalTheory_Mem_FieldsEx_pde_dvd
import Theorems.hex_09.hex_7b.Thm_GlobalTheory_Mem_FieldsEx_rootOne_mem_ray
import Theorems.hex_05.hex_a8.Thm_GlobalTheory_Mem_Fld_imField_le_iff
import Theorems.hex_8e.hex_56.Thm_GlobalTheory_Mem_Fld_listField_le_iff
import Theorems.hex_67.hex_60.Thm_GlobalTheory_Mem_Fld_modulus_ne_zero
import Theorems.hex_d9.hex_88.Thm_GlobalTheory_Mem_Fld_natIdeal_ne_bot
import Theorems.hex_8e.hex_db.Thm_GlobalTheory_Published_PrincipalIdealSt_of_isRayFieldIn
import Theorems.hex_39.hex_80.Thm_GlobalTheory_T_cmTypeNorm_generator_of_kummerField_le
import Theorems.hex_e1.hex_4f.Thm_P2M_GlobalTheory_Mem_FieldsEx_pde__dvd_62ac8e7cfc85
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld GlobalTheory.Mem.BaseExt
  GlobalTheory.Mem.FieldsEx
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.KsBase
namespace GlobalTheory.Mem.KsBase
theorem _root_.solution (hR : RayField) (hP : PrincipalIdealSt) (P : Pre) (f : GlobalTheory.Mem.Top.Fr P)
    (δ : FieldDat P) : listField δ f ≤ δ.Om ∧ ∃ B : Base, B.toPre = P ∧ B.KsC = listField δ f := by
  have hO : listField δ f ≤ δ.Om := listField_le_Om δ f
  have := host_cplx P
  have := finite_Om δ
  have : FiniteDimensional ℚ (listField δ f) :=
    FiniteDimensional.of_injective (IntermediateField.inclusion hO).toLinearMap (IntermediateField.inclusion_injective hO)
  obtain ⟨h1, -, h3, h4, -, h6⟩ := (listField_le_iff δ f).1 le_rfl
  have hm : 1 ≤ P.R.m := le_trans one_le_two P.R.two_le_m
  refine ⟨hO, exists_base_of_contents P _ ((imField_le_iff _).1 h1) h4
    (h3 (rootOne_mem_ray _ (modulus_ne_zero P) (pde_dvd P) δ.isRay))
    (h3 (rootOne_mem_ray _ (modulus_ne_zero P) (pde'_dvd P) δ.isRay))
    (cycField_le_iff.1 ((le_sup_right.trans le_sup_left).trans (h6 1 le_rfl hm)))
    (fun 𝔞 => span_eq_of_isPrincipal _ _ _ 𝔞
      (hP.of_isRayFieldIn hR (natIdeal_ne_bot (modulus_ne_zero P)) δ.isRay h3 𝔞))
    fun j hj hj' => GlobalTheory.T.cmTypeNorm_generator_of_kummerField_le P δ _ j (h6 j hj hj')⟩
end GlobalTheory.Mem.KsBase
