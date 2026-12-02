-- Prove2me | solution 1 for GlobalTheory.SW.DblEx.dbl_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:21:15.212455+00:00
-- url     : https://prove2.me/submissions/692db315-a820-46a2-8ead-4cea1cb10a69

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
import Theorems.hex_ae.hex_95.Thm_GlobalTheory_SW_DblEx_dblz_surj
import Theorems.hex_0a.hex_c3.Thm_GlobalTheory_SW_DblEx_exists_isDbl
import Theorems.hex_27.hex_e6.Thm_GlobalTheory_FiniteNet_dom_nonempty
import Theorems.hex_83.hex_3d.Thm_GlobalTheory_HyperbolicCusp_dom_nonempty
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_SW_Base_isType_data
import Theorems.hex_f4.hex_7d.Thm_GlobalTheory_SW_DblPoint_dblZ_mem
import Theorems.hex_01.hex_2b.Thm_GlobalTheory_SW_DblPoint_det_aAnti_ne_zero
import Theorems.hex_b6.hex_d3.Thm_GlobalTheory_SW_DblPoint_det_aLin_ne_zero
import Theorems.hex_cc.hex_2e.Thm_GlobalTheory_T_hermitianTheta_summable_and_determines_testFn
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblEx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} (X : Data E r)
  (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.SW.DblEx
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ φ₁ φ₂ : TF n g, IsSB φ₁ → IsSB φ₂ → IsSB (dbl X bas idx φ₁ φ₂) ∧ IsDbl X bas idx φ₁ φ₂ (dbl X bas idx φ₁ φ₂) ∧ ∀ ψ, IsSB ψ → IsDbl X bas idx φ₁ φ₂ ψ → ψ = dbl X bas idx φ₁ φ₂ := by
  intro E _ _ _ r X g bas idx n hs hn φ₁ φ₂ h₁ h₂
  have h := exists_isDbl X bas idx hs hn h₁ h₂
  have hd : dbl X bas idx φ₁ φ₂ = h.choose := dif_pos h
  obtain ⟨a, b⟩ := hd ▸ h.choose_spec
  refine ⟨a, b, fun ψ hψ hψ' => ?_⟩
  obtain ⟨x, hx⟩ := FiniteNet.dom_nonempty X
  refine (GlobalTheory.T.hermitianTheta_summable_and_determines_testFn E X.Ψ (Base.isType_data X) n r ψ hψ _ (DblPoint.dblZ_mem hx hx)).2 _ a
    fun z z' => ?_
  obtain ⟨z₁, w, rfl, rfl⟩ := dblz_surj E r X g idx n x hx x hx z z'
  have hk : kZero X idx x x z₁ w ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ =>
    mul_ne_zero (inv_ne_zero (pow_ne_zero _ (mul_ne_zero (DblPoint.det_aLin_ne_zero hx hx τ)
      (DblPoint.det_aAnti_ne_zero hx hx τ)))) (Complex.exp_ne_zero _)
  exact mul_left_cancel₀ hk ((hψ' x hx x hx z₁ w).symm.trans (b x hx x hx z₁ w))
end GlobalTheory.SW.DblEx
