-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CmpBundlesModel.hyps_inhabited
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:17:51.75253+00:00
-- url     : https://prove2.me/submissions/e795bdba-77a7-41f8-b8fb-209fbdc4f5e8

import Mathlib
import Definitions.hex_37.hex_50.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_AdelicGroupAlgebraActionInjective
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_fa.hex_fc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLieLieModel
import Definitions.hex_6f.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SystemPrimesDistinctLevelsGeThree
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_10.hex_1d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GaIsHTFormOver
import Definitions.hex_24.hex_eb.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ExistsDiff
import Theorems.hex_6b.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_CmpBundlesModel_hyps_twist
import Theorems.hex_01.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_CmpBundlesModel_normal_int
import Theorems.hex_55.hex_7e.Thm_GlobalTheory_CompanionTheory_Ar_CmpBundlesModel_htLat_one
import Theorems.hex_1f.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_isCptGen_fractionRing
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CmpBundlesModel
open AlgebraicGeometry CategoryTheory Limits NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.CompanionTheory.Ar.CmpBundlesModel
theorem _root_.solution (g : HostAut H) : ∃ (ξ : Sp ℚ ⟶ Sp ℤ), ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme (Sp ℤ) ∧ IsCptGen ξ ∧
    ∃ (t t' : SAB H (Sp ℤ)) (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (M : LieModel t.G ξ V)
      (M' : LieModel t'.G ξ V) (ρ ρ' : 𝓞 E →+* Module.End ℚ V), Nontrivial V ∧ Hyps g t t' M M' ρ ρ' ∧
      ∃ r, (M.htLat 1).IsVB r ⊤ ∧ (M'.htLat 1).IsVB r ⊤ := by
  let t : SAB H (Sp ℤ) := GlobalTheory.Models.Inhab.trivTriple H (splitTorus (Sp ℤ) (𝓞 E)) (GlobalTheory.Diag.isSemiAbelian _ _)
    (GlobalTheory.Diag.diagAct _ _ _)
  let ξ : Sp ℚ ⟶ Sp ℤ := CptModel.pt (algebraMap ℤ ℚ)
  let M : LieModel t.G ξ (𝓞 E →+ ℚ) := TorusModel.lieModel ξ
  obtain ⟨ρ, h⟩ := hyps_twist g t M
  refine ⟨ξ, normal_int, CptModel.isCptGen_fractionRing, t, twistSAB t g, _, inferInstance, inferInstance, M, M, ρ, _, ?_, h,
    _, htLat_one ξ (Module.finBasis ℤ (𝓞 E)), htLat_one ξ (Module.finBasis ℤ (𝓞 E))⟩
  refine ⟨0, (Int.castAddHom ℚ).comp (Algebra.trace ℤ (𝓞 E)).toAddMonoidHom, fun h0 => ?_⟩
  have h1 := DFunLike.congr_fun h0 1
  have h2 : Algebra.trace ℤ (𝓞 E) 1 = (Module.finrank ℤ (𝓞 E) : ℤ) := by
    simpa using Algebra.trace_algebraMap (S := 𝓞 E) (1 : ℤ)
  simp [h2] at h1
  exact (Module.finrank_pos (R := ℤ) (M := 𝓞 E)).ne' (by exact_mod_cast h1.symm)
end GlobalTheory.CompanionTheory.Ar.CmpBundlesModel
