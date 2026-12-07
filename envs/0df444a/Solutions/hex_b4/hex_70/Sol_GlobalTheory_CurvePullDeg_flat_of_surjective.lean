-- Prove2me | solution 1 for GlobalTheory.CurvePullDeg.flat_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:23:05.377684+00:00
-- url     : https://prove2.me/submissions/8cdcdc1c-ba3a-4b89-b430-25c38ff1c0bd

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
import Definitions.hex_1a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeAndEigenDegrees
import Definitions.hex_54.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberFinitePushforward
import Definitions.hex_10.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPointResidueNonzero
import Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldMapFiniteOfQuasiFinite
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_fc.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineBundleGlobalSectionsDimCongrPicardClass
import Definitions.hex_b3.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleOfDensePart
import Definitions.hex_12.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfSurjective
import Theorems.hex_40.hex_3f.Thm_GlobalTheory_CurvePullDeg_map_genericPoint
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_8a.hex_0d.Thm_GlobalTheory_PushInv_stalkSpecializes_injective
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_1b.hex_b6.Thm_GlobalTheory_VB_IsSmoothProjCurve_isPrincipalIdealRing_stalk
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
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
import Theorems.hex_77.hex_7c.Thm_ReciprocityTheory_L2DbarEstimates_Ck_continuous
import Theorems.hex_d4.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
open GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurvePullDeg
variable {k : Type} [Field k] {C C' : Scheme.{0}} [Algebra k Γ(C, ⊤)] [IsIntegral C]
  [Algebra k Γ(C', ⊤)] [IsIntegral C']
namespace GlobalTheory.CurvePullDeg
theorem _root_.solution (hC : IsSmoothProjCurve k C) (π : C' ⟶ C) [Surjective π] : Flat π := by
  have hη := map_genericPoint π
  refine Flat.of_stalkMap π fun x => ?_
  have hF : IsField (C.presheaf.stalk (π (genericPoint C'))) := by
    rw [hη]; exact Field.toIsField C.functionField
  have hg : Function.Injective (π.stalkMap (genericPoint C')).hom := by
    refine (injective_iff_map_eq_zero _).2 fun a h0 => ?_
    by_contra ha
    obtain ⟨c, hc⟩ := hF.mul_inv_cancel ha
    have := congrArg (π.stalkMap (genericPoint C')).hom hc
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have h : genericPoint C' ⤳ x := genericPoint_specializes x
  have hπ : π (genericPoint C') ⤳ π x := h.map π.continuous
  have hinj : Function.Injective (π.stalkMap x).hom := by
    refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    apply GlobalTheory.PushInv.stalkSpecializes_injective hπ
    rw [map_zero]
    apply hg
    rw [map_zero, Scheme.Hom.stalkSpecializes_stalkMap_apply π (genericPoint C') x h a, ha, map_zero]
  haveI := hC.isPrincipalIdealRing_stalk (π x)
  haveI : IsDedekindDomain (C.presheaf.stalk (π x)) := inferInstance
  letI := (π.stalkMap x).hom.toAlgebra
  show Module.Flat _ _
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  intro b hb
  obtain ⟨⟨a, ha⟩, hab⟩ := (Submodule.mem_torsion_iff b).1 hb
  have ha0 : (π.stalkMap x).hom a ≠ 0 := fun h0 =>
    nonZeroDivisors.ne_zero ha (hinj (h0.trans (map_zero _).symm))
  have : (π.stalkMap x).hom a * b = 0 := hab
  exact (Submodule.mem_bot _).2 ((mul_eq_zero.1 this).resolve_left ha0)
end GlobalTheory.CurvePullDeg
