-- Prove2me | solution 1 for GlobalTheory.ArcQ.NormalForm.isLieComb_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:07:26.108156+00:00
-- url     : https://prove2.me/submissions/9146bd11-d520-4960-a167-f1f6fde44d36

import Mathlib
import Definitions.hex_b4.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFramedPointChangedByLetters
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_7c.hex_2c.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArcTheta
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_0d.hex_72.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_IsSmulPtSmulPt
import Definitions.hex_fb.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTangentOfIsLieImage
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeExistsUniqueOfSamePoint
import Definitions.hex_0a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTangentModuleUniversalGroupStatement
import Definitions.hex_26.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsOpenImmersionJKPowerSeries
import Definitions.hex_fb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsIntegralElemOfIsAlgebraicInt
import Definitions.hex_31.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeExistsUniqueInvertible
import Definitions.hex_ef.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameChangeComposeInvertBaseChangeTriangularStatement
import Definitions.hex_70.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueConstantTangentVectorsAlongArcStatement
import Definitions.hex_1f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LieImgIffIsLieCombStatement
import Definitions.hex_db.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaGeneratorEqRootOfUnityMulStatement
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNormalFormArcDatumFramedPointRootOfUnity
import Theorems.hex_76.hex_e9.Thm_GlobalTheory_ArcQ_NormalForm_isLieComb_iff
import Theorems.hex_1b.hex_7a.Thm_GlobalTheory_ArcQ_NormalForm_dual_over
import Theorems.hex_81.hex_6f.Thm_GlobalTheory_ArcQ_NormalForm_dual_scale
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_36.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieComb_iff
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
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.NormalForm
open MonoidalCategory CartesianMonoidalCategory MonObj
variable {S : Type} [CommRing S] {G : Over (Sp S)} [GrpObj G]
variable {A : Type} [CommRing A] {G₀ : Over (Sp A)} [GrpObj G₀] {f : A →+* S} {F : G.left ⟶ G₀.left}
  (hF : IsGrpPullback G G₀ (spMap f) F)
include hF
namespace GlobalTheory.ArcQ.NormalForm
theorem _root_.solution {n : ℕ} {cf : Fin n → A} {v : Fin n → (epsR A ⟶ G₀)} {w : epsR A ⟶ G₀}
    {u : Fin n → (epsR S ⟶ G)} {w' : epsR S ⟶ G} (hu : ∀ i, (u i).left ≫ F = spMap (dualMap f) ≫ (v i).left)
    (hw : w'.left ≫ F = spMap (dualMap f) ≫ w.left) (h : IsLieComb cf v w) : IsLieComb (fun i => f (cf i)) u w' := by
  rw [isLieComb_iff] at h ⊢
  let U : Over.mk ((epsR S).hom ≫ spMap f) ⟶ epsR A := Over.homMk (spMap (dualMap f)) (dual_over f)
  have e₁ := map_list_prod (pushHom hF (epsR S)) (List.ofFn fun i => sc (f (cf i)) ≫ u i)
  have e₂ := map_list_prod (preHom (G := G₀) U) (List.ofFn fun i => sc (cf i) ≫ v i)
  rw [List.map_ofFn] at e₁ e₂
  have e₃ : (pushHom hF (epsR S)) ∘ (fun i => sc (f (cf i)) ≫ u i) = (preHom (G := G₀) U) ∘ fun i => sc (cf i) ≫ v i :=
    funext fun i => Over.OverMorphism.ext (by
      show (spMap (epsScaleR (f (cf i))) ≫ (u i).left) ≫ F =
        spMap (dualMap f) ≫ spMap (epsScaleR (cf i)) ≫ (v i).left
      rw [Category.assoc, hu, ← Category.assoc, ← Category.assoc, dual_scale])
  rw [e₃, ← e₂, ← h] at e₁
  apply Over.OverMorphism.ext
  apply hF.1.hom_ext
  · exact hw.trans (congrArg (·.left) e₁).symm
  · rw [Over.w, Over.w]
end GlobalTheory.ArcQ.NormalForm
