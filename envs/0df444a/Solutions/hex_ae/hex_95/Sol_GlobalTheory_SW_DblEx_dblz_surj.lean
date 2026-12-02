-- Prove2me | solution 1 for GlobalTheory.SW.DblEx.dblz_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:12:07.281661+00:00
-- url     : https://prove2.me/submissions/09849b19-eba2-4b93-af9c-94ec71551dd6

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Definitions.hex_26.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetOfThickPoints
import Definitions.hex_c3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThHEqThSDictionary
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_b1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFnStatement
import Definitions.hex_1e.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticSiegelActionMemUpperHalfSpaceAndCocyclStatement
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticActionOfPeriodLatticeMapStatement
import Definitions.hex_a1.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelThetaMulConjEqBlockThetaStatement
import Definitions.hex_c9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticDoubledHermitianCoordinatesStatement
import Definitions.hex_2a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianQuadFormRationalCoordsHermitianStatement
import Definitions.hex_fc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetDoubledCoordinatesToRationalCoordsStatement
import Definitions.hex_d8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariantStatement
import Definitions.hex_31.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplecticStatement
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Theorems.hex_be.hex_e0.Thm_GlobalTheory_SW_DblPer_det_Gm
import Theorems.hex_76.hex_aa.Thm_GlobalTheory_SW_DblPer_kappa_ne
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_SW_DblPer_of_row
import Theorems.hex_01.hex_2b.Thm_GlobalTheory_SW_DblPoint_det_aAnti_ne_zero
import Theorems.hex_b6.hex_d3.Thm_GlobalTheory_SW_DblPoint_det_aLin_ne_zero
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblEx
namespace GlobalTheory.SW.DblEx
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), ∀ x₁ ∈ X.dom, ∀ x₂ ∈ X.dom, ∀ z z' : CM X.Ψ n r, ∃ z₁ w : Fin n → Fin g → ℂ, dblz X idx x₁ x₂ z₁ w = z ∧ dblz' X idx x₁ x₂ z₁ w = z' := by
  intro E _ _ _ r X g idx n x₁ hx₁ x₂ hx₂ z z'
  have hk : ∀ τ : X.Ψ, τ.1 X.κ0 ≠ 0 := fun τ => (map_ne_zero _).2 (DblPer.kappa_ne X)
  have hG : ∀ τ : X.Ψ, IsUnit (X.Gm.map τ.1).det := fun τ => (DblPer.det_Gm X τ.1).isUnit
  have hA : ∀ τ, IsUnit (aLin X x₁ x₂ τ).det := fun τ =>
    (DblPoint.det_aLin_ne_zero hx₁ hx₂ τ).isUnit
  have hB : ∀ τ, IsUnit (aAnti X x₁ x₂ τ).det := fun τ =>
    (DblPoint.det_aAnti_ne_zero hx₁ hx₂ τ).isUnit
  let u : Fin n → X.Ψ → Fin r → ℂ := fun k τ =>
    aAnti X x₁ x₂ τ *ᵥ (X.Gm.map τ.1)⁻¹ *ᵥ ((-(τ.1 X.κ0 / 2))⁻¹ • z τ k)
  let v : Fin n → X.Ψ → Fin r → ℂ := fun k τ =>
    aLin X x₁ x₂ τ *ᵥ (((τ.1 X.κ0 / 2)⁻¹ • z' τ k) ᵥ* (X.Gm.map τ.1)⁻¹)
  refine ⟨fun k i => if ((idx i).2 : ℕ) < X.p0 then u k (idx i).1 (idx i).2 else v k (idx i).1 (idx i).2,
    fun k i => if ((idx i).2 : ℕ) < X.p0 then v k (idx i).1 (idx i).2 else u k (idx i).1 (idx i).2,
    ?_, ?_⟩
  · funext τ k
    simp only [dblz, DblPer.of_row, Equiv.apply_symm_apply]
    rw [show (fun a : Fin r => if (a : ℕ) < X.p0 then (if (a : ℕ) < X.p0 then u k τ a else v k τ a)
      else (if (a : ℕ) < X.p0 then v k τ a else u k τ a)) = u k τ from
      funext fun a => by split_ifs <;> rfl]
    simp only [u, mulVec_mulVec, ← Matrix.mul_assoc]
    rw [nonsing_inv_mul_cancel_right _ _ (hB τ), mul_nonsing_inv _ (hG τ), one_mulVec,
      smul_inv_smul₀ (neg_ne_zero.2 (div_ne_zero (hk τ) two_ne_zero))]
  · funext τ k
    simp only [dblz', DblPer.of_row, Equiv.apply_symm_apply]
    rw [show (fun a : Fin r => if (a : ℕ) < X.p0 then (if (a : ℕ) < X.p0 then v k τ a else u k τ a)
      else (if (a : ℕ) < X.p0 then u k τ a else v k τ a)) = v k τ from
      funext fun a => by split_ifs <;> rfl]
    simp only [v, mulVec_mulVec]
    rw [nonsing_inv_mul _ (hA τ), one_mulVec, vecMul_vecMul, nonsing_inv_mul _ (hG τ), vecMul_one,
      smul_inv_smul₀ (div_ne_zero (hk τ) two_ne_zero)]
end GlobalTheory.SW.DblEx
