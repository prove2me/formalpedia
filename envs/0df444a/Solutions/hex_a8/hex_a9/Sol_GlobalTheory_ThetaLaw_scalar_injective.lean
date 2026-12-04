-- Prove2me | solution 1 for GlobalTheory.ThetaLaw.scalar_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:57:31.680014+00:00
-- url     : https://prove2.me/submissions/cc6fce56-215d-46d2-a97a-e2b5f3ac92d3

import Mathlib
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SpanEqTopOfFunctionals
import Definitions.hex_f7.hex_32.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsTranslatedPullOfIsTransPull
import Definitions.hex_d2.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSymmetricLiftOddOrderLocalRing
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
import Definitions.hex_d9.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_MixCore
import Definitions.hex_9c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEndPullEndPull
import Theorems.hex_a7.hex_23.Thm_GlobalTheory_ThetaLaw_tval_scalar
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_ad.hex_b3.Thm_GlobalTheory_CommPairing_translT_fst
import Theorems.hex_ae.hex_a3.Thm_GlobalTheory_ExtendLineBundle_unit_ext
import Theorems.hex_05.hex_0e.Thm_GlobalTheory_KerPow_translPt_one
import Theorems.hex_93.hex_28.Thm_GlobalTheory_MulSplit_translPt_one
import Theorems.hex_e4.hex_d5.Thm_GlobalTheory_MulSplit_translT_one
import Theorems.hex_04.hex_89.Thm_GlobalTheory_MulSplit_translT_translT
import Theorems.hex_70.hex_85.Thm_GlobalTheory_SecRingIso_sv_add
import Theorems.hex_e3.hex_9f.Thm_GlobalTheory_SecTwist_translPt_one
import Theorems.hex_63.hex_f9.Thm_GlobalTheory_ThetaAct_sv_add
import Theorems.hex_e4.hex_bb.Thm_GlobalTheory_ThetaAct_sv_ext
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_ThetaAct_sv_smul
import Theorems.hex_2a.hex_34.Thm_GlobalTheory_ThetaAct_translPt_one
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_ThetaAct_translT_one
import Theorems.hex_50.hex_a3.Thm_GlobalTheory_ThetaAct_translT_snd
import Theorems.hex_80.hex_69.Thm_GlobalTheory_ThetaAct_translT_translT
import Theorems.hex_f5.hex_76.Thm_GlobalTheory_ThetaScalar_translT_one
import Theorems.hex_93.hex_60.Thm_GlobalTheory_TorusNil_exists_chart
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart
import Theorems.hex_3f.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Pdiv_PullbackComparison_unit_ext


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CommPairing (tval translT_fst)
open GlobalTheory.ThetaAct (sv sv_ext sv_add sv_smul translT_translT translT_one translT_snd translPt_one)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaLaw
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {k : ℤ} {T : Over S}
variable {L : RigLB A}
variable (L k T)
variable {L k T}
namespace GlobalTheory.ThetaLaw
theorem _root_.solution : Function.Injective (scalar k T L) := fun c d h => by
  refine unit_ext fun y _ => ?_
  choose J hJ using fun χ : T.left ⟶ A.left => exists_chart L.isLB (χ y)
  have e : (ptSecT A (1 : T ⟶ A)).left ≫ (fst T A).left = 𝟙 _ := by rw [← Over.comp_left, ptSecT, lift_fst]; rfl
  have a := tval_scalar (k := k) c (ptSecT A (1 : T ⟶ A)).left y hJ
  have b := tval_scalar (k := k) d (ptSecT A (1 : T ⟶ A)).left y hJ
  rw [e] at a b
  rw [← a, ← b, h]
end GlobalTheory.ThetaLaw
