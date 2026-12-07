-- Prove2me | solution 1 for GlobalTheory.DoublingEv.L2RightPartial.partR_lintegral_sq_eq_const_mul_of_mem_schA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:06:45.66848+00:00
-- url     : https://prove2.me/submissions/876a21d4-23b3-45f5-bb76-d4f4d4e1d7d7

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjMapApply
import Definitions.hex_70.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialRightPreservesL2Norm
import Definitions.hex_05.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierRightIsometryL2
import Theorems.hex_fb.hex_a3.Thm_GlobalTheory_DblEval_L2RightPartial_partR_lintegral_sq_eq_const_mul_of_mem_schA
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK MeasureTheory GlobalTheory.DoublingEv
open scoped Matrix ENNReal
noncomputable section
open GlobalTheory GlobalTheory.DoublingEv GlobalTheory.DoublingEv.L2RightPartial
namespace GlobalTheory.DoublingEv.L2RightPartial
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (κ κ' : Type) [Fintype κ] [Fintype κ']
    (A : ((κ' → AF F) → ℂ) →ₗ[ℂ] ((κ' → AF F) → ℂ)),
    (∀ Φ ∈ schA F (κ ⊕ κ'), partR (κ := κ) A Φ ∈ schA F (κ ⊕ κ')) →
    (∀ μ : @Measure (κ' → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
      ∃ c : ℝ≥0∞, ∀ φ ∈ schA F κ', ∫⁻ x, ‖A φ x‖ₑ ^ 2 ∂μ = c * ∫⁻ x, ‖φ x‖ₑ ^ 2 ∂μ) →
    ∀ μ : @Measure (κ ⊕ κ' → AF F) (borel _), @Measure.IsAddHaarMeasure _ _ _ (borel _) μ →
      ∃ c : ℝ≥0∞, ∀ Φ ∈ schA F (κ ⊕ κ'), ∫⁻ x, ‖partR (κ := κ) A Φ x‖ₑ ^ 2 ∂μ = c * ∫⁻ x, ‖Φ x‖ₑ ^ 2 ∂μ := by
  intro F _ _ κ κ' _ _ A hmem hA μ hμ
  exact GlobalTheory.DblEval.L2RightPartial.partR_lintegral_sq_eq_const_mul_of_mem_schA (κ := κ) A hA hmem μ hμ
end GlobalTheory.DoublingEv.L2RightPartial
