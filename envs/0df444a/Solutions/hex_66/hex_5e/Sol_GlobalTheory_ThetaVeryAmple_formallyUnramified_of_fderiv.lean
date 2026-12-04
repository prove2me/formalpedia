-- Prove2me | solution 1 for GlobalTheory.ThetaVeryAmple.formallyUnramified_of_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:39:19.670292+00:00
-- url     : https://prove2.me/submissions/1e56cc4a-373b-4c19-af02-7f487111bfd2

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
import Theorems.hex_7c.hex_fc.Thm_GlobalTheory_ThetaVeryAmple_formallyUnramified_of_derivations
import Theorems.hex_4b.hex_1d.Thm_GlobalTheory_ThetaVeryAmple_isHolFamily_comp
import Theorems.hex_6b.hex_6b.Thm_GlobalTheory_ThetaVeryAmple_der_appLE
import Theorems.hex_71.hex_45.Thm_GlobalTheory_ThetaVeryAmple_fst_evalPt
import Theorems.hex_ec.hex_a9.Thm_GlobalTheory_ThetaVeryAmple_snd_evalPt_eq_der
import Theorems.hex_ea.hex_34.Thm_GlobalTheory_ThetaVeryAmple_constFn_eq_appLE
import Theorems.hex_dd.hex_0c.Thm_P2M_GlobalTheory_ThetaVeryAmple_resG_constFn__1257358dde6b
import Theorems.hex_e1.hex_ea.Thm_GlobalTheory_ComplexPoints_top_le_preimage_iff
import Theorems.hex_cf.hex_c3.Thm_GlobalTheory_HolChart_exists_holomorphic_chart
import Theorems.hex_57.hex_90.Thm_GlobalTheory_ProjModelDim_IsHolFamily_der_apply
import Theorems.hex_76.hex_3b.Thm_GlobalTheory_ProjModelDim_IsHolFamily_der_constFn
import Theorems.hex_bc.hex_04.Thm_GlobalTheory_ProjModelDim_IsHolFamily_der_mul
import Theorems.hex_dc.hex_38.Thm_GlobalTheory_ProjModelDim_IsHolFamily_fderiv_eq_zero
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_44.hex_4b.Thm_GlobalTheory_TangentOrigin_evalPt_res
import Theorems.hex_d1.hex_82.Thm_GlobalTheory_TangentOrigin_exists_evalPt_eq
import Theorems.hex_13.hex_cd.Thm_GlobalTheory_TangentOrigin_ext_evalPt
import Theorems.hex_6c.hex_76.Thm_GlobalTheory_TangentOrigin_top_le_preimage_iff
import Theorems.hex_e2.hex_1d.Thm_GlobalTheory_existsUnique_point_of_ringHom
import Theorems.hex_8f.hex_ae.Thm_GlobalTheory_exists_holomorphic_section_of_etale
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_05.hex_64.Thm_GlobalTheory_top_le_preimage_comp
import Theorems.hex_65.hex_fe.Thm_GlobalTheory_top_le_preimage_mono
import Theorems.hex_3c.hex_ae.Thm_P2M_GlobalTheory_valAt__comp_7a5ff8fa895a
import Theorems.hex_a7.hex_af.Thm_P2M_GlobalTheory_valAt__rules_bb0546efa0f1
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
theorem _root_.solution (hsm : SmoothOfRelativeDimension g X.hom) [LocallyOfFiniteType φ]
    (hex : Function.Surjective ex) (hol : IsHolFamily fun z => (ex z).left) (hp : φ ≫ p = X.hom)
    (htan : ∀ z ξ, (∀ (V : Y.Opens) (b : Γ(Y, V)), ⊤ ≤ ((ex z).left ≫ φ) ⁻¹ᵁ V →
      fderiv ℂ (fun y => valAt' ((ex y).left ≫ φ) V b) z ξ = 0) → ξ = 0) : FormallyUnramified φ := by
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth g X.hom
  refine ⟨fun {V} hV {U} hU hUV => ?_⟩
  refine formallyUnramified_of_derivations
    ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ X.hom.appLE ⊤ U le_top).hom
    ((X.hom.finiteType_appLE (isAffineOpen_top _) hU le_top).comp
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).2)) _
    (φ.finiteType_appLE hV hU hUV) fun e he D hD hD0 => ?_
  obtain ⟨x, ⟨hz, hx⟩, -⟩ := existsUnique_point_of_ringHom X U hU e he
  obtain ⟨z, rfl⟩ := hex x
  obtain ⟨w, hwU, hwe⟩ := exists_evalPt_eq hU (dualHom e D hD)
  have hw : spMap fstC ≫ w = (ex z).left := by
    refine ext_evalPt hU ((top_le_preimage_iff w U).1 hwU) hz (RingHom.ext fun f => ?_)
    rw [evalPt_spMap_comp fstC w U hwU, hwe]
    exact (hx f).symm.trans (valAt'_eq_evalPt _ _ hz f)
  obtain ⟨W, σ, U₀, t, -, hW0, hσ, hU₀, -, ht, -, hdet⟩ := HolChart.exists_holomorphic_chart valAt'_rules
    existsUnique_point_of_ringHom exists_holomorphic_section_of_etale X g hsm (ex z)
  have hz₀ : ⊤ ≤ (ex z).left ⁻¹ᵁ U₀ := hσ ▸ (ht 0 hW0).1
  have hw₀ : ⊤ ≤ w ⁻¹ᵁ U₀ := (top_le_preimage_iff w _).2 (hw ▸ hz₀)
  have hc : ∀ ξ a, hol.der hz₀ ξ (constFn X.hom U₀ a) = 0 := fun ξ a =>
    hol.der_constFn hz₀ ξ X.hom (fun y => Over.w (ex y)) a
  let T : (Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ) :=
    LinearMap.pi fun i => (fderiv ℂ (fun y => valAt' (ex y).left U₀ (t i)) z).toLinearMap
  have hT : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro ξ hξ
    have h0 := hdet _ (hc ξ) (hol.der_mul hz₀ ξ) fun i => congrFun hξ i
    refine htan z ξ fun V' b hV' => ?_
    have := hol.fderiv_eq_zero hU₀ hz₀ ((top_le_preimage_comp _ φ V').1 hV') (ξ := ξ)
      (fun f => DFunLike.congr_fun h0 f) ((φ.app V').hom b)
    simpa only [valAt'_comp] using this
  let D₀ : Γ(X.left, U₀) →+ ℂ :=
    (TrivSqZeroExt.sndHom ℂ ℂ).toAddMonoidHom.comp (evalPt w U₀ hw₀).toAddMonoidHom
  have hD₀ : ∀ f, D₀ f = (evalPt w U₀ hw₀ f).snd := fun _ => rfl
  obtain ⟨ξ, hξ⟩ := LinearMap.injective_iff_surjective.1 hT fun i => D₀ (t i)
  have h1 : D₀ - hol.der hz₀ ξ = 0 := by
    refine hdet _ (fun a => ?_) (fun f f' => ?_) fun i => sub_eq_zero.2 (congrFun hξ i).symm
    · have hi : ⊤ ≤ w ⁻¹ᵁ (U ⊓ U₀) := le_inf hwU hw₀
      rw [AddMonoidHom.sub_apply, hc, sub_zero, hD₀, ← evalPt_res w inf_le_right hw₀ hi, resG_constFn',
        ← resG_constFn' X.hom (inf_le_left : U ⊓ U₀ ≤ U), evalPt_res w inf_le_left hwU hi, hwe,
        constFn_eq_appLE hp hUV]
      exact hD0 _
    · simp only [AddMonoidHom.sub_apply, hD₀, map_mul, DualNumber.snd_mul, fst_evalPt hw, hol.der_mul]
      ring
  have h2 : ∀ f, D f = hol.der hz ξ f := fun f =>
    (congrArg (fun q => (q f).snd) hwe).symm.trans (snd_evalPt_eq_der hol hw hU₀ hz₀ hz hw₀ hwU ξ
      (fun f => sub_eq_zero.1 (DFunLike.congr_fun h1 f)) f)
  have hzV : ⊤ ≤ ((ex z).left ≫ φ) ⁻¹ᵁ V := (top_le_preimage_comp _ φ V).2 (top_le_preimage_mono _ hUV hz)
  obtain rfl : ξ = 0 := htan z ξ fun V' b hV' => (isHolFamily_comp hol φ).fderiv_eq_zero hV hzV hV'
    (fun b => (der_appLE hol φ hUV hz ξ b).symm.trans ((h2 _).symm.trans (hD0 b))) b
  ext f
  rw [h2, IsHolFamily.der_apply, map_zero]
  rfl
end GlobalTheory.ThetaVeryAmple
