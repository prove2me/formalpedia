-- Prove2me | solution 1 for GlobalTheory.ChartCrit.openChart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:06:56.151498+00:00
-- url     : https://prove2.me/submissions/4f9dc779-3ab1-4cd7-9241-db472d85943e

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_c4.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyParamInjectiveOfGeomFiberInjectiStatement
import Definitions.hex_fd.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionOfMonoLiftSmallArtinExtensionsStatement
import Definitions.hex_83.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothInjectiveFamilyLiftsSmallArtinianStatement
import Definitions.hex_3b.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyOpenChartAffineFiniteTypeStatement
import Definitions.hex_be.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFamilyChartAffineOfChartFiniteTypeStatement
import Definitions.hex_fe.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleFamilyChartOfAffineParametersStatement
import Definitions.hex_71.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenChartOfSmoothFamilyGeomFibreInjective
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_T_additiveFamily_chart_affine_of_chart_finiteType
import Theorems.hex_53.hex_4e.Thm_GlobalTheory_T_isOpenImmersion_of_mono_lift_smallArtinExtensions
import Theorems.hex_a0.hex_7c.Thm_GlobalTheory_T_lineBundleFamilyChart_of_affine_parameters
import Theorems.hex_1e.hex_3f.Thm_GlobalTheory_T_lineBundleFamilyParamInjective_of_geomFiberInjective
import Theorems.hex_0b.hex_0a.Thm_GlobalTheory_T_lineBundleFamily_openChart_affine_finiteType
import Theorems.hex_53.hex_e5.Thm_GlobalTheory_T_smoothInjectiveFamily_lifts_small_artinian
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartCrit
namespace GlobalTheory.ChartCrit
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ (U : Over (Sp R)) (M : LB (A ⊗ U).left), SmoothOfRelativeDimension g U.hom → Fam A M → FibInj A M → IsChart A M := by
  intro R _ _ A _ g hA hAg U M hU hM hF
  have hUf : LocallyOfFiniteType U.hom := by
    haveI := hU
    haveI : Smooth U.hom := SmoothOfRelativeDimension.smooth g _
    infer_instance
  have hI : Inj A M := GlobalTheory.T.lineBundleFamilyParamInjective_of_geomFiberInjective R A hA U M hUf hM hF
  refine ⟨hM, hI, ?_⟩
  intro T N hN
  refine GlobalTheory.T.lineBundleFamilyChart_of_affine_parameters (Sp R) A hA U M hM hI ?_ T N hN
  intro T _ N hN
  refine GlobalTheory.T.additiveFamily_chart_affine_of_chart_finiteType R A hA U M hM ?_ T N hN
  intro T _ hT N hN
  exact GlobalTheory.T.lineBundleFamily_openChart_affine_finiteType R A hA U M hUf hM hI (fun f _ _ _ h => GlobalTheory.T.isOpenImmersion_of_mono_lift_smallArtinExtensions f h) T hT N hN
    (GlobalTheory.T.smoothInjectiveFamily_lifts_small_artinian R A g hA hAg U M hU hM hI T N hN)
end GlobalTheory.ChartCrit
