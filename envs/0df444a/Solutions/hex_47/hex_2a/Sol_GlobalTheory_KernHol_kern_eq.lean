-- Prove2me | solution 1 for GlobalTheory.KernHol.kern_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:21:26.118414+00:00
-- url     : https://prove2.me/submissions/e48da98a-9d59-4f6c-a63b-f581a4a6f8d5

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
import Theorems.hex_4e.hex_6c.Thm_GlobalTheory_KernHol_kZero_eq
import Theorems.hex_ce.hex_ef.Thm_P2M_GlobalTheory_KernHol_differentiable_inner__90c81061ebe1
import Theorems.hex_99.hex_62.Thm_GlobalTheory_KernHol_differentiable_kRed
import Theorems.hex_5a.hex_ea.Thm_GlobalTheory_KernHol_polyDeriv_bal
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_CanTh_polyDeriv_const_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
theorem _root_.solution {J : Type} [Fintype J] {P : J → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)}
    (hP : ∀ j, Harm.IsHarmonic (P j)) {x₁ x₂ : Frame X.Ψ r} (h₁ : x₁ ∈ X.dom) (h₂ : x₂ ∈ X.dom) :
    kern X hr idx P x₁ x₂ =
      ∑ j, polyDeriv (P j) (letterDir X hr idx) (inner₂ X hr idx (barP (P j)) x₁ x₂) 0 := by
  obtain ⟨γ, γ', h⟩ := kZero_eq (n := n) X hr idx h₁ h₂
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← polyDeriv_bal X hr idx (hP j) γ' (differentiable_inner₂ X hr idx _ h₁ h₂)]
  congr 1
  funext z
  rw [funext (h z), polyDeriv_bal X hr idx (Q := barP (P j)) ((hP j).map _) γ
    ((differentiable_kRed X idx h₁ h₂ z).const_mul _)]
  exact CanTh.polyDeriv_const_mul _ _ isOpen_univ
    (differentiable_kRed X idx h₁ h₂ z).differentiableOn _ trivial
end GlobalTheory.KernHol
