-- Prove2me | solution 1 for GlobalTheory.KernHol.kern_hol_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:25:48.154143+00:00
-- url     : https://prove2.me/submissions/46574331-a78d-44d7-a424-7ba55dedda5e

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
import Theorems.hex_4b.hex_40.Thm_P2M_GlobalTheory_KernHol_differentiableOn_inner__8adcd0b368c3
import Theorems.hex_47.hex_2a.Thm_GlobalTheory_KernHol_kern_eq
import Theorems.hex_2c.hex_67.Thm_GlobalTheory_KernHol_outer_rmul
import Theorems.hex_15.hex_32.Thm_GlobalTheory_CanTh_differentiableOn_polyDeriv_param
import Theorems.hex_e7.hex_4e.Thm_GlobalTheory_PerMove_rmul_mem_GG
import Theorems.hex_c6.hex_cf.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_isOpen_dom
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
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
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.KernHol
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.KernHol
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ) (c : X.Ψ → Fin q0 → ℕ) (c' : X.Ψ → Fin X.p0 → ℕ) (m : ℕ) (P : Fin m → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)), Even n → (∀ j, P j ∈ Harm.rowHighest ℂ c c') → ∀ x₂ ∈ X.dom, DifferentiableOn ℂ (fun x₁ => kern X hr idx P x₁ x₂) X.dom ∧ ∀ x₁ ∈ X.dom, ∀ b ∈ Bor X.Ψ r, kern X hr idx P (rmul x₁ b) x₂ = bchar (wtOf X hr c c' n) b * kern X hr idx P x₁ x₂ := by
  intro E _ _ _ r X g q0 hr idx n c c' m P _ hP x₂ h₂
  have hH (j) : Harm.IsHarmonic (P j) := (Harm.mem_rowHighest_iff.1 (hP j)).1
  refine ⟨DifferentiableOn.congr ?_ fun x hx => kern_eq X hr idx hH hx h₂, fun x hx b hb => ?_⟩
  · exact DifferentiableOn.fun_sum fun j _ => CanTh.differentiableOn_polyDeriv_param
      (FourierCoefficientDomain.isOpen_dom X) (differentiableOn_inner₂ X hr idx (barP (P j)) h₂) (P j) _ 0
  · rw [kern_eq X hr idx hH (PerMove.rmul_mem_GG hx hb) h₂, kern_eq X hr idx hH hx h₂,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => outer_rmul X hr idx (hP j) _ hx h₂ hb
end GlobalTheory.KernHol
