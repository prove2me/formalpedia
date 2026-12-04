-- Prove2me | solution 1 for GlobalTheory.ThetaVeryAmple.isClosedImmersion_of_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:06:38.16459+00:00
-- url     : https://prove2.me/submissions/2551757b-501d-4bfb-ba97-3d69ee895dcf

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_99.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemThetaDomainIffIsSiegelAddTranspose
import Definitions.hex_98.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsMulDotProductLeOfIsCompactThetaDomain
import Definitions.hex_33.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_DifferentiableOnThetaProdOfNormal
import Definitions.hex_89.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ClassicalThetaLevelAndLinearIndependent
import Definitions.hex_14.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RiemannThetaLevelOneNeZero
import Definitions.hex_39.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsApplySubSmulNeZeroAndApplyAddNeZero
import Definitions.hex_b6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MulVecOfRealVecAddMemSpanPeriodLattice
import Definitions.hex_fd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemPeriodLatticeOfThetaTranslateEqUnitMul
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_LevelThreeSeparatesPoints
import Definitions.hex_36.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_LevelThreeSeparatesTangentVectors
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_c7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsTestFunctionsSubsetOfMemNhds
import Definitions.hex_ea.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEtaleCoordsVanishing
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqMulOfMemSpan
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RelAmpleThetaBundleProjectiveModel
import Definitions.hex_77.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemPeriodLatticeOfExpThetaLinForm
import Definitions.hex_bd.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FormallyUnramifiedOfDerivations
import Theorems.hex_66.hex_5e.Thm_GlobalTheory_ThetaVeryAmple_formallyUnramified_of_fderiv
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_0a.Thm_GlobalTheory_ThetaAmple_opens_le_of_points
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped BigOperators Real
open GlobalTheory GlobalTheory.ThetaVeryAmple
open ProjModelDim TangentOrigin
variable {g : ℕ} {X : Over (Sp ℂ)} {Y : Scheme.{0}} {ex : (Fin g → ℂ) → (𝟙_ (Over (Sp ℂ)) ⟶ X)}
  {φ : X.left ⟶ Y} {p : Y ⟶ Sp ℂ}
namespace GlobalTheory.ThetaVeryAmple
theorem _root_.solution (hsm : SmoothOfRelativeDimension g X.hom) [IsProper X.hom] [IsProper p]
    (hex : Function.Surjective ex) (hol : IsHolFamily fun z => (ex z).left) (hp : φ ≫ p = X.hom)
    (hinj : ∀ z z', (ex z).left ≫ φ = (ex z').left ≫ φ → ex z = ex z')
    (htan : ∀ z ξ, (∀ (V : Y.Opens) (b : Γ(Y, V)), ⊤ ≤ ((ex z).left ≫ φ) ⁻¹ᵁ V →
      fderiv ℂ (fun y => valAt' ((ex y).left ≫ φ) V b) z ξ = 0) → ξ = 0) : IsClosedImmersion φ := by
  have : IsProper (φ ≫ p) := hp ▸ inferInstance
  have : IsProper φ := IsProper.of_comp φ p
  have := formallyUnramified_of_fderiv hsm hex hol hp htan
  have hs : (pullback.diagonal φ).opensRange = ⊤ := by
    refine top_le_iff.1 (ThetaAmple.opens_le_of_points (pullback.fst φ φ ≫ X.hom) fun y hy _ => ?_)
    obtain ⟨z, hz⟩ := hex (Over.homMk (y ≫ pullback.fst φ φ) ((Category.assoc _ _ _).trans hy))
    obtain ⟨z', hz'⟩ := hex (Over.homMk (y ≫ pullback.snd φ φ) ((Category.assoc _ _ _).trans (by
      rw [← hp, ← pullback.condition_assoc, hp]; exact hy)))
    have e := hinj z z' (by
      rw [hz, hz']
      exact (Category.assoc _ _ _).trans ((congrArg _ pullback.condition).trans (Category.assoc _ _ _).symm))
    have e' : y ≫ pullback.fst φ φ = y ≫ pullback.snd φ φ := congrArg CommaMorphism.left (hz.symm.trans (e.trans hz'))
    have e'' : (y ≫ pullback.fst φ φ) ≫ pullback.diagonal φ = y := by
      refine pullback.hom_ext ?_ ?_
      · simp
      · simp [e']
    intro a _
    exact ⟨(y ≫ pullback.fst φ φ) a, congrArg (fun q => q a) e''⟩
  have : IsIso (pullback.diagonal φ) := isIso_of_isOpenImmersion_of_opensRange_eq_top _ hs
  have : Mono φ := (pullback.isIso_diagonal_iff φ).1 this
  exact (IsClosedImmersion.iff_isProper_and_mono φ).2 ⟨inferInstance, inferInstance⟩
end GlobalTheory.ThetaVeryAmple
