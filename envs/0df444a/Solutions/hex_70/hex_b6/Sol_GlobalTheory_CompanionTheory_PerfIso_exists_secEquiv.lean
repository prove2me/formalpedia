-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerfIso.exists_secEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:34:26.81921+00:00
-- url     : https://prove2.me/submissions/727a6151-9b4b-4323-90b4-2f90db7ca33b

import Mathlib
import Definitions.hex_e4.hex_9a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CubeTheorem_LBSpreads
import Definitions.hex_ba.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProjOverOfIsProjOverBase
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_9a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_FirstCohomologyVanishesOfIsoOfIsGen
import Definitions.hex_c8.hex_89.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdIso
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_85.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectOfGenericIso
import Theorems.hex_30.hex_82.Thm_GlobalTheory_CompanionTheory_PerfIso_isoRel_of_inv
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_c6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_exists_isoRel
import Theorems.hex_7d.hex_b6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_isoRel_inj_left
import Theorems.hex_1e.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_DVR_FlatBC_isoRel_inj_right
import Theorems.hex_a3.hex_31.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linCombIso_isGen
import Theorems.hex_f8.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linCombIso_res
import Theorems.hex_48.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tu_def
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_ed.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_invIso_spec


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AbLaw GlobalTheory.SpreadingModels
open ReciprocityTheory.ChartRestriction.G.DVR (tu_def wu linCombIso_res linCombIso_isGen)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC ReciprocityTheory.ChartRestriction.G.Semi.Transport
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerfIso
variable {X Y : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.PerfIso
theorem _root_.solution {A B : LB Y} (hA : A.IsLB) (hB : B.IsLB) (w : LB.Iso A B) (hw : w.IsGen) :
    ∃ E : LB.Sec A ≃ LB.Sec B, ∀ s, IsoRel w s (E s) := by
  choose F hF using fun s => exists_isoRel hA hB hw s
  have hinj : Function.Injective F := fun s t h =>
    isoRel_inj_left hB (hF s) (by rw [h]; exact hF t)
  have hsurj : Function.Surjective F := fun t => by
    obtain ⟨s, hs⟩ := exists_isoRel hB hA (invIso_spec hA hB w hw).1 t
    exact ⟨s, isoRel_inj_right hA (hF s) (isoRel_of_inv w hs)⟩
  exact ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, hF⟩
end GlobalTheory.CompanionTheory.PerfIso
