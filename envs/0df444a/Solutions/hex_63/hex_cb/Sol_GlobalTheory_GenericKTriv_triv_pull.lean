-- Prove2me | solution 1 for GlobalTheory.GenericKTriv.triv_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:43:11.299611+00:00
-- url     : https://prove2.me/submissions/3fadd30d-7595-4c5c-af40-ab9291e64019

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_dd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_AdelicGL2ExtOfLocalComponents
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowEqScaleAndExistsUniqueTorsion
import Definitions.hex_d2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubeProjectiveAbelianSchemeAffineBaseStatement
import Definitions.hex_c7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStrOfTrivTheta
import Definitions.hex_c2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteFlatSurjectiveMulByNAbelianSchemeStatement
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RatioTranslate
import Definitions.hex_b1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubWeilPerfectOfGenericStatement
import Definitions.hex_1c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteSections
import Definitions.hex_81.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KTrivOfGeometricPointsAndTangentsStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_36.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOfGen
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_d9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_KrullDimLEAndIsLocalRingQuotientPow
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushHomBijective
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_3f.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_down
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.AbLaw
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenericKTriv
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A']
  {φ : A'.left ⟶ A.left} {L : LB A.left} {L' : LB A'.left}
namespace GlobalTheory.GenericKTriv
theorem _root_.solution (h : IsGrpPullback A' A f φ) (hL : L.IsLB) (hL' : L'.IsLB) (e : LBIso L' (L.pull φ))
    {T : Over S'} (x : T ⟶ A') (hx : Triv (Out.translDiff A L (pushHom h T x))) :
    Triv (Out.translDiff A' L' x) := by
  obtain ⟨w, hw⟩ := e
  obtain ⟨c, hc⟩ := hx
  let T₀ : Over S := Over.mk (T.hom ≫ f)
  let a : Over.mk ((T ⊗ A').hom ≫ f) ⟶ T₀ := Over.homMk (fst T A').left (by
    show (fst T A').left ≫ T.hom ≫ f = (T ⊗ A').hom ≫ f
    rw [← Category.assoc, Over.w])
  let j : Over.mk ((T ⊗ A').hom ≫ f) ⟶ T₀ ⊗ A := lift a (pushPt h.1.w (snd T A'))
  have k₂ : j.left ≫ (snd T₀ A).left = (snd T A').left ≫ φ := congrArg (fun q => q.left) (lift_snd a (pushPt h.1.w (snd T A')))
  have k₁ : j.left ≫ ((fst T₀ A ≫ pushHom h T x) * snd T₀ A).left = ((fst T A' ≫ x) * snd T A').left ≫ φ := by
    have e : j ≫ ((fst T₀ A ≫ pushHom h T x) * snd T₀ A) = (a ≫ pushHom h T x) * pushPt h.1.w (snd T A') := by
      rw [MonObj.comp_mul, lift_fst_assoc, lift_snd]
    have e₁ := h.2 (T ⊗ A') (fst T A' ≫ x) (snd T A') (a ≫ pushHom h T x) (pushPt h.1.w (snd T A'))
      (Category.assoc (fst T A').left x.left φ).symm rfl
    rw [← e] at e₁
    exact e₁
  have h4 : Triv (LB.LinComb L (K := Fin 2) (fun i => j.left ≫
      ![(lift (fst T₀ A ≫ pushHom h T x) (snd T₀ A) ≫ μ[A]).left, (snd T₀ A).left] i) ![1, -1]) :=
    ⟨_, DVR.pullGen_isGen _ _ _ c hc _⟩
  have h3 : (fun i => j.left ≫
      ![(lift (fst T₀ A ≫ pushHom h T x) (snd T₀ A) ≫ μ[A]).left, (snd T₀ A).left] i) =
      fun i => ![(lift (fst T A' ≫ x) (snd T A') ≫ μ[A']).left, (snd T A').left] i ≫ φ := by
    funext i
    fin_cases i
    exacts [k₁, k₂]
  rw [h3] at h4
  obtain ⟨c', hc'⟩ := h4
  exact exists_down ((isGen_iff w).1 hw) hL hL' c' hc'
end GlobalTheory.GenericKTriv
