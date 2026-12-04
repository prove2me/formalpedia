-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.NformRed.symplectic_reduction_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T02:20:45.28731+00:00
-- url     : https://prove2.me/submissions/be28d11c-5a9d-4a95-92b8-1d340adcc055

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_5b.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KernelsMatrix
import Definitions.hex_8e.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_AssemblyAnalytic
import Definitions.hex_84.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_FactorialBounds_Assembly
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_90.hex_12.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFundamentalDomainMeanNormSqThetaChar
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_1e.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_CoordSiegel
import Definitions.hex_d1.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_AssemblySympl
import Definitions.hex_bc.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealPartGramInSymplecticGroup
import Theorems.hex_63.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_NformRed_hermForm_sum_sum
import Theorems.hex_62.hex_6a.Thm_GlobalTheory_CompanionTheory_Ar_NformRed_re_int_mul
import Theorems.hex_ac.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_NformRed_im_int_mul
import Theorems.hex_3f.hex_0b.Thm_GlobalTheory_CompanionTheory_Ar_NformRed_congr_apply
import Theorems.hex_3b.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_NformRed_cast_symplectic
import Theorems.hex_ea.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_NformRed_left_inv_transpose
import Theorems.hex_c3.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_NformRed_twist_apply
import Theorems.hex_2a.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_NformRed_coe_sum_smul
import Theorems.hex_fe.hex_17.Thm_GlobalTheory_IsSymplecticFamily_linearIndependent
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_4e.hex_66.Thm_GroundTheory_Global_gaussianSchwartz_apply
import Theorems.hex_35.hex_09.Thm_P2M_GroundTheory_Heights__Heights_BoundedHomogeneousZero_full_ef63a293944f
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_73.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_GaussianSum_full_da70242a602d
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_3f.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_MonomialNormLowerBound_full_cdcb0e9a3e5b
import Theorems.hex_3b.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_PlueckerKernel_full_0e215ab8bdc7
import Theorems.hex_cf.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_PlueckerNormSq_full_625fc931aa02
import Theorems.hex_32.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_PlueckerUnitBound_full_219efb4e39c1
import Theorems.hex_db.hex_56.Thm_P2M_GroundTheory_Heights__Heights_RootsOfUnityDense_full_0509397123d1
import Theorems.hex_fe.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_SlopeParameterChoice_full_e66365b0f0a4
import Theorems.hex_32.hex_69.Thm_P2M_GroundTheory_Heights__Heights_SupOfOrthonormalSum_full_452e380f2703
import Theorems.hex_7f.hex_05.Thm_P2M_GroundTheory_Heights__Heights_SymplBoxVolume_full_124a8834cd01
import Theorems.hex_fc.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_SymplCons_full_24422ee7b88d
import Theorems.hex_88.hex_42.Thm_P2M_GroundTheory_Heights__Heights_SymplDetBound_full_90c2a3da827d
import Theorems.hex_b1.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_SymplDetSchur_full_696d556fa325
import Theorems.hex_d7.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_SymplExtMem_full_263f8d144087
import Theorems.hex_b1.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_SymplExtVecMul_full_cff591dd7f94
import Theorems.hex_5b.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_SymplFirstRow_full_3c1970a9afa2
import Theorems.hex_84.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_SymplGcd_full_0e86f68fd859
import Theorems.hex_a5.hex_42.Thm_P2M_GroundTheory_Heights__Heights_SymplGramMem_full_933b3170e8b8
import Theorems.hex_52.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_SymplMinBound_full_1ce05e53c6bb
import Theorems.hex_94.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_SymplMinExists_full_96dfb1987bd8
import Theorems.hex_23.hex_50.Thm_P2M_GroundTheory_Heights__Heights_SymplMinkowskiBox_full_6220b8e4ff58
import Theorems.hex_0f.hex_75.Thm_P2M_GroundTheory_Heights__Heights_SymplOmegaMem_full_f82f048ef7a1
import Theorems.hex_15.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_SymplOrbit_full_f11e39a0004f
import Theorems.hex_17.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_SymplQuadDiag_full_a047aaed7512
import Theorems.hex_03.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_SymplReduceConj_full_21895c9cef51
import Theorems.hex_8d.hex_88.Thm_P2M_GroundTheory_Heights__Heights_SymplReduceMem_full_4312e29b3093
import Theorems.hex_fa.hex_66.Thm_P2M_GroundTheory_Heights__Heights_SymplReducePosDef_full_38d398850a51
import Theorems.hex_ae.hex_28.Thm_P2M_GroundTheory_Heights__Heights_SymplReduceStep_full_61d22dc2fddd
import Theorems.hex_35.hex_00.Thm_P2M_GroundTheory_Heights__Heights_SymplShortPrim_full_140321f45ec8
import Theorems.hex_f5.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_SymplStep_full_ce4abf6141a5
import Theorems.hex_bb.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_SymplTwoRow_full_8e580cd05bd7
import Theorems.hex_49.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_SymplecticReduction_full_d854ccd98b08
import Theorems.hex_9b.hex_21.Thm_P2M_GroundTheory_Heights__Heights_ThetaBound_full_73403fc592fe
import Theorems.hex_44.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_ThetaMean_full_421522b84ac5
import Theorems.hex_68.hex_61.Thm_P2M_GroundTheory_Heights__Heights_ThirdDifferenceConstant_full_f6296b5c1fce
import Theorems.hex_21.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_TorsionEquidistribution_full_debeaa3e0da5
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Global.gaussianSchwartz_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.NformRed
open scoped Matrix
variable {g : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.NformRed
theorem _root_.solution :
    ∀ (g : ℕ) [NeZero g] (Λ : Submodule ℤ (Fin g → ℂ)) (Hm : Matrix (Fin g) (Fin g) ℂ)
    (bs : Module.Basis (Fin g ⊕ Fin g) ℤ Λ),
    Hm.IsHermitian → (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) →
    (∀ α β, (hermForm Hm (bs α : Fin g → ℂ) (bs β : Fin g → ℂ)).im = Matrix.J (Fin g) ℝ α β) →
    (Matrix.of fun α β => (hermForm Hm (bs α : Fin g → ℂ) (bs β : Fin g → ℂ)).re) ∈ Matrix.symplecticGroup (Fin g) ℝ →
    (Matrix.of fun α β => (hermForm Hm (bs α : Fin g → ℂ) (bs β : Fin g → ℂ)).re).PosDef →
    ∃ (bs' : Module.Basis (Fin g ⊕ Fin g) ℤ Λ) (ρ : ℝ),
      0 < ρ ∧ ρ ^ 2 ≤ 2 * g ∧
      (∀ α β, (hermForm Hm (bs' α : Fin g → ℂ) (bs' β : Fin g → ℂ)).im = Matrix.J (Fin g) ℝ α β) ∧
      (hermForm Hm (bs' (Sum.inl 0) : Fin g → ℂ) (bs' (Sum.inl 0) : Fin g → ℂ)).re = ρ ^ 2 ∧
      (∀ l : Λ, l ≠ 0 → ρ ^ 2 ≤ (hermForm Hm (l : Fin g → ℂ) (l : Fin g → ℂ)).re) ∧
      (Matrix.of fun i j : Fin g => (hermForm Hm (bs' (Sum.inl i) : Fin g → ℂ) (bs' (Sum.inl j) : Fin g → ℂ)).re).det ≤
        ρ ^ 2 * (2 * g) ^ (g - 1) := by
  intro g _ Λ Hm bs hHm hpos him hsymp hposdef
  set G : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ :=
    Matrix.of fun α β => (hermForm Hm (bs α : Fin g → ℂ) (bs β : Fin g → ℂ)).re with hG
  obtain ⟨ρsq, hleast, hle, P, hP, hfirst, hdet⟩ := SymplecticReduction.full g G hsymp hposdef
  have hqf : ∀ v : Fin g ⊕ Fin g → ℤ, qf G (intVec v) =
      (hermForm Hm (∑ α, v α • (bs α : Fin g → ℂ)) (∑ α, v α • (bs α : Fin g → ℂ))).re := by
    intro v
    rw [hermForm_sum_sum, Complex.re_sum]
    simp only [Complex.re_sum, re_int_mul, qf, intVec, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [hG, Matrix.of_apply]
    ring
  have hne : ∀ v : Fin g ⊕ Fin g → ℤ, v ≠ 0 → ∑ α, v α • (bs α : Fin g → ℂ) ≠ 0 := by
    intro v hv h0
    apply hv
    have h1 : (∑ α, v α • bs α : Λ) = 0 := by
      apply Subtype.ext
      rw [coe_sum_smul]
      exact h0
    funext α
    exact Fintype.linearIndependent_iff.1 bs.linearIndependent v h1 α
  have hρpos : 0 < ρsq := by
    obtain ⟨v, hv, hval⟩ := hleast.1
    rw [hval, hqf]
    exact hpos _ (hne v hv)
  have hb' : ∀ α, ((twist bs P _ (left_inv_transpose hP) α : Λ) : Fin g → ℂ) =
      ∑ β, P α β • (bs β : Fin g → ℂ) := by
    intro α
    rw [twist_apply, coe_sum_smul]
  have hre : ∀ α δ, (hermForm Hm ((twist bs P _ (left_inv_transpose hP) α : Λ) : Fin g → ℂ)
      ((twist bs P _ (left_inv_transpose hP) δ : Λ) : Fin g → ℂ)).re =
      (P.map (Int.cast : ℤ → ℝ) * G * (P.map (Int.cast : ℤ → ℝ))ᵀ) α δ := by
    intro α δ
    rw [hb', hb', hermForm_sum_sum, congr_apply]
    simp only [Complex.re_sum, re_int_mul, hG, Matrix.of_apply]
  have him' : ∀ α δ, (hermForm Hm ((twist bs P _ (left_inv_transpose hP) α : Λ) : Fin g → ℂ)
      ((twist bs P _ (left_inv_transpose hP) δ : Λ) : Fin g → ℂ)).im = Matrix.J (Fin g) ℝ α δ := by
    intro α δ
    rw [hb', hb', hermForm_sum_sum, ← cast_symplectic hP, congr_apply]
    simp only [Complex.im_sum, im_int_mul, him]
  refine ⟨twist bs P _ (left_inv_transpose hP), Real.sqrt ρsq, Real.sqrt_pos.2 hρpos, ?_, him', ?_,
    ?_, ?_⟩
  · rw [Real.sq_sqrt hρpos.le]
    exact hle
  · rw [Real.sq_sqrt hρpos.le, hre]
    exact hfirst
  · intro l hl
    rw [Real.sq_sqrt hρpos.le]
    have hv : (fun α => bs.repr l α) ≠ 0 := by
      intro h0
      apply hl
      have : bs.repr l = 0 := by
        ext α
        exact congrFun h0 α
      simpa using this
    have hsum : (l : Fin g → ℂ) = ∑ α, bs.repr l α • (bs α : Fin g → ℂ) := by
      rw [← coe_sum_smul, bs.sum_repr]
    rw [hsum, ← hqf (fun α => bs.repr l α)]
    exact hleast.2 ⟨_, hv, rfl⟩
  · rw [Real.sq_sqrt hρpos.le]
    have : (Matrix.of fun i j : Fin g =>
        (hermForm Hm ((twist bs P _ (left_inv_transpose hP) (Sum.inl i) : Λ) : Fin g → ℂ)
          ((twist bs P _ (left_inv_transpose hP) (Sum.inl j) : Λ) : Fin g → ℂ)).re) =
        (P.map (Int.cast : ℤ → ℝ) * G * (P.map (Int.cast : ℤ → ℝ))ᵀ).toBlocks₁₁ := by
      ext i j
      simp only [Matrix.of_apply, hre, Matrix.toBlocks₁₁]
    rw [this]
    exact hdet
end GlobalTheory.CompanionTheory.Ar.NformRed
