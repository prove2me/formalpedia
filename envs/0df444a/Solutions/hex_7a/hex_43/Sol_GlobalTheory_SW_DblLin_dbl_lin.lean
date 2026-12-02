-- Prove2me | solution 1 for GlobalTheory.SW.DblLin.dbl_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:33:57.995153+00:00
-- url     : https://prove2.me/submissions/88f2e893-3b9c-41a2-a1be-5bcc4223af6f

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_0d.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianHeisenbergOperatorLawsStatement
import Definitions.hex_b1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFnStatement
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ConjugateConjugate
import Definitions.hex_c0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenberg
import Theorems.hex_0f.hex_40.Thm_GlobalTheory_SW_DblLin_thA_add
import Theorems.hex_23.hex_30.Thm_GlobalTheory_SW_DblLin_thA_smul
import Theorems.hex_e1.hex_18.Thm_GlobalTheory_SW_DblLin_thH_smul
import Theorems.hex_92.hex_28.Thm_GlobalTheory_SW_DblLin_thH_add
import Theorems.hex_5d.hex_11.Thm_GlobalTheory_SW_DblLin_isDbl_heis
import Theorems.hex_6c.hex_59.Thm_GlobalTheory_SW_DblPer_cols
import Theorems.hex_7c.hex_7b.Thm_GlobalTheory_SW_WeilAct_thH_add
import Theorems.hex_f4.hex_5d.Thm_GlobalTheory_SW_WeilAct_thH_smul
import Theorems.hex_e8.hex_04.Thm_GlobalTheory_SW_dblZ_mem_Hn
import Theorems.hex_68.hex_da.Thm_GlobalTheory_SW_heisG_laws
import Theorems.hex_1e.hex_28.Thm_GlobalTheory_T_doubledHermitianTestFunction_spec
import Theorems.hex_48.hex_9b.Thm_GlobalTheory_T_hermitianHeisenbergOperator_laws
import Theorems.hex_66.hex_28.Thm_GlobalTheory_T_rationalSchwartzBruhat_algebra_integral_linear
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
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
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (hermForm)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblLin
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.SW.DblLin
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ φ₁ φ₂ : TF n g, IsSB φ₁ → IsSB φ₂ → (∀ ψ, IsSB ψ → dbl X bas idx (φ₁ + ψ) φ₂ = dbl X bas idx φ₁ φ₂ + dbl X bas idx ψ φ₂ ∧ dbl X bas idx φ₁ (φ₂ + ψ) = dbl X bas idx φ₁ φ₂ + dbl X bas idx φ₁ ψ) ∧ (∀ a b : ℂ, dbl X bas idx (a • φ₁) (b • φ₂) = (a * conj b) • dbl X bas idx φ₁ φ₂) ∧ ∀ y₁ y₂ : Matrix (Fin n) (Fin r) E, dbl X bas idx (heisG X bas y₁ φ₁) (heisG X bas y₂ φ₂) = heisH (Matrix.fromCols y₁ y₂ * dblT X).toCols₁ (Matrix.fromCols y₁ y₂ * dblT X).toCols₂ (dbl X bas idx φ₁ φ₂) := by
  intro E _ _ _ r X g bas idx n hs hn φ₁ φ₂ hφ₁ hφ₂
  have ex := GlobalTheory.T.doubledHermitianTestFunction_spec E r X g bas idx n hs hn
  obtain ⟨s, d, -⟩ := ex φ₁ φ₂ hφ₁ hφ₂
  refine ⟨fun ψ hψ => ⟨?_, ?_⟩, fun a b => ?_, fun y₁ y₂ => ?_⟩
  · obtain ⟨s', d', -⟩ := ex ψ φ₂ hψ hφ₂
    refine ((ex _ _ (GlobalTheory.T.rationalSchwartzBruhat_algebra_integral_linear _ _ _ _ _ hφ₁ hψ).1 hφ₂).2.2 _ (GlobalTheory.T.rationalSchwartzBruhat_algebra_integral_linear _ _ _ _ _ s s').1
      fun x₁ h₁ x₂ h₂ z w => ?_).symm
    obtain ⟨hΨ, hZ, -⟩ := dblZ_mem_Hn E r X x₁ h₁ x₂ h₂
    rw [thA_add idx hs h₁ hφ₁ hψ, thH_add hΨ s s' hZ, add_mul, mul_add, d x₁ h₁ x₂ h₂,
      d' x₁ h₁ x₂ h₂]
  · obtain ⟨s', d', -⟩ := ex φ₁ ψ hφ₁ hψ
    refine ((ex _ _ hφ₁ (GlobalTheory.T.rationalSchwartzBruhat_algebra_integral_linear _ _ _ _ _ hφ₂ hψ).1).2.2 _ (GlobalTheory.T.rationalSchwartzBruhat_algebra_integral_linear _ _ _ _ _ s s').1
      fun x₁ h₁ x₂ h₂ z w => ?_).symm
    obtain ⟨hΨ, hZ, -⟩ := dblZ_mem_Hn E r X x₁ h₁ x₂ h₂
    rw [thA_add idx hs h₂ hφ₂ hψ, thH_add hΨ s s' hZ, map_add, mul_add, mul_add, d x₁ h₁ x₂ h₂,
      d' x₁ h₁ x₂ h₂]
  · refine ((ex _ _ ((GlobalTheory.T.rationalSchwartzBruhat_algebra_integral_linear _ _ _ _ _ hφ₁ hφ₁).2.1 a)
      ((GlobalTheory.T.rationalSchwartzBruhat_algebra_integral_linear _ _ _ _ _ hφ₂ hφ₂).2.1 b)).2.2 _ ((GlobalTheory.T.rationalSchwartzBruhat_algebra_integral_linear _ _ _ _ _ s s).2.1 _)
      fun x₁ h₁ x₂ h₂ z w => ?_).symm
    rw [thA_smul, thA_smul, thH_smul, map_mul, mul_mul_mul_comm, d x₁ h₁ x₂ h₂, mul_left_comm]
  · have hG := (heisG_laws E r X g bas idx n hs hn).2.2.2
    rw [DblPer.cols, toCols₁_fromCols, toCols₂_fromCols]
    exact ((ex _ _ (hG y₁ φ₁ hφ₁).1 (hG y₂ φ₂ hφ₂).1).2.2 _
      (GlobalTheory.T.hermitianHeisenbergOperator_laws E X.Ψ X.cmType n r hn _ _ _ s).1 (isDbl_heis idx hs hn hφ₁ hφ₂ s d y₁ y₂)).symm
end GlobalTheory.SW.DblLin
