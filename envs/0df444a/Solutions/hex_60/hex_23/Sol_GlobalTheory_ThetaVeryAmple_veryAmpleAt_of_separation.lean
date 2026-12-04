-- Prove2me | solution 1 for GlobalTheory.ThetaVeryAmple.veryAmpleAt_of_separation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:07:54.625663+00:00
-- url     : https://prove2.me/submissions/a50dc72c-3ab2-49fc-bb3e-14639dd04bb8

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
import Theorems.hex_e3.hex_80.Thm_GlobalTheory_ThetaVeryAmple_veryAmpleAt_of_isClosedImmersion
import Theorems.hex_69.hex_13.Thm_GlobalTheory_ThetaVeryAmple_isClosedImmersion_of_fderiv
import Theorems.hex_7a.hex_ba.Thm_GlobalTheory_ThetaVeryAmple_mem_nonzeroLocus_iff
import Theorems.hex_42.hex_fa.Thm_P2M_GlobalTheory_ThetaVeryAmple_valAt__secRatio_c2ee7fd512a9
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_87.hex_3e.Thm_GlobalTheory_Cartier_mem_nonzeroLocus_iff
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_0a.Thm_GlobalTheory_ThetaAmple_opens_le_of_points
import Theorems.hex_91.hex_6b.Thm_GlobalTheory_ThetaAmple_top_le_preimage_iSup
import Theorems.hex_d7.hex_ab.Thm_GlobalTheory_fderiv_eq_mul_of_ratio
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_05.hex_64.Thm_GlobalTheory_top_le_preimage_comp
import Theorems.hex_51.hex_a2.Thm_P2M_GlobalTheory_valAt__appLE_1af07a5a9e22
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f3.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isProper_str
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
variable {X : Over (Sp ℂ)} [GrpObj X] {L : LB X.left} {g : ℕ} (u : HolUnif X L g) (hL : L.IsLB) {M : ℕ}
include hL
namespace GlobalTheory.ThetaVeryAmple
theorem _root_.solution [IsProper X.hom] (hsm : SmoothOfRelativeDimension g X.hom) {K : ℕ}
    (s : Fin (K + 1) → (lbPow L M).Sec) (θ : Fin (K + 1) → (Fin g → ℂ) → ℂ) (hθ : ∀ j, Differentiable ℂ (θ j))
    (hs : ∀ j, u.IsFnPow M (s j) (θ j))
    (h₀ : ∀ z, ∃ f ∈ Submodule.span ℂ (Set.range θ), f z ≠ 0)
    (h₁ : ∀ z z' κ, (∀ f ∈ Submodule.span ℂ (Set.range θ), f z = κ * f z') → u.ex z = u.ex z')
    (h₂ : ∀ z ξ κ, (∀ f ∈ Submodule.span ℂ (Set.range θ), fderiv ℂ f z ξ = κ * f z) → ξ = 0) :
    Out.VeryAmpleAt X L M := by
  have hsp : ∀ z z' κ, (∀ j, θ j z = κ * θ j z') → ∀ f ∈ Submodule.span ℂ (Set.range θ), f z = κ * f z' := by
    intro z z' κ h f hf
    induction hf using Submodule.span_induction with
    | mem f hf => obtain ⟨j, rfl⟩ := hf; exact h j
    | zero => simp
    | add f f' _ _ e e' => rw [Pi.add_apply, Pi.add_apply, e, e', mul_add]
    | smul c f _ e => rw [Pi.smul_apply, Pi.smul_apply, e, smul_eq_mul, smul_eq_mul, mul_left_comm]
  have hne : ∀ z, ∃ j, θ j z ≠ 0 := fun z => by
    by_contra! h
    obtain ⟨f, hf, h0⟩ := h₀ z
    exact h0 ((hsp z z 0 (fun j => (h j).trans (zero_mul _).symm) f hf).trans (zero_mul _))
  have hcov : ⨆ i, Out.nonzeroLocus (s i) = ⊤ := by
    refine top_le_iff.1 (ThetaAmple.opens_le_of_points X.hom fun x hx _ => ?_)
    obtain ⟨z, hz⟩ := u.ex_onto (Over.homMk x hx)
    obtain rfl : (u.ex z).left = x := congrArg CommaMorphism.left hz
    exact (ThetaAmple.top_le_preimage_iSup _ _).2
      ((hne z).imp fun j hj => (mem_nonzeroLocus_iff u hL (hs j) z).2 hj)
  refine veryAmpleAt_of_isClosedImmersion hL s hcov ?_
  set φ := ProjSpace.toProj X.hom s hcov
  have hch : ∀ i z, ⊤ ≤ ((u.ex z).left ≫ φ) ⁻¹ᵁ ProjSpace.chart ℂ K i ↔ θ i z ≠ 0 := fun i z => by
    rw [top_le_preimage_comp, ProjSpace.toProj_preimage_chart]
    exact mem_nonzeroLocus_iff u hL (hs i) z
  have hval : ∀ i j z, θ i z ≠ 0 →
      valAt' ((u.ex z).left ≫ φ) _ (ProjSpace.ratio ℂ K i j) = θ j z / θ i z := fun i j z hz => by
    rw [← valAt'_secRatio u hL (hs i) (hs j) hz, ← ProjSpace.pullRatio_toProj X.hom s hcov]
    exact (valAt'_appLE _ φ _ _ _ _ ((mem_nonzeroLocus_iff u hL (hs i) z).2 hz)).symm
  have := isProper_str ℂ K
  refine isClosedImmersion_of_fderiv hsm u.ex_onto u.hol (ProjSpace.toProj_str X.hom s hcov)
    (fun z z' e => ?_) fun z ξ h => ?_
  · obtain ⟨i, hi⟩ := hne z
    have hi' : θ i z' ≠ 0 := (hch i z').1 (e ▸ (hch i z).2 hi)
    refine h₁ z z' (θ i z / θ i z') (hsp _ _ _ fun j => ?_)
    have := (hval i j z hi).symm.trans ((congrArg (fun q => valAt' q _ (ProjSpace.ratio ℂ K i j)) e).trans
      (hval i j z' hi'))
    field_simp at this ⊢
    linear_combination this
  · obtain ⟨i, hi⟩ := hne z
    exact h₂ z ξ _ (fderiv_eq_mul_of_ratio θ hθ i z ξ hi _ (hval i) fun j => h _ _ ((hch i z).2 hi))
end GlobalTheory.ThetaVeryAmple
