-- Prove2me | solution 1 for GlobalTheory.FoldLe.unfold_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:50:24.661306+00:00
-- url     : https://prove2.me/submissions/11096a23-2a94-4ef5-bf13-2829485bd71b

import Mathlib
import Definitions.hex_eb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegral
import Theorems.hex_10.hex_ec.Thm_GlobalTheory_FoldLe_tsum_lintegral_le
import Theorems.hex_e1.hex_9c.Thm_GlobalTheory_FoldLe_measurableConstSMul_subgroup
import Theorems.hex_c5.hex_dd.Thm_GlobalTheory_FoldLe_smulInvariant_subgroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.FoldLe
namespace GlobalTheory.FoldLe
theorem _root_.solution {G₁ : Type} [Group G₁] [MeasurableSpace G₁] (ν : Measure G₁) (Γ : Subgroup G₁)
    [Countable Γ] (hmul : ∀ g : G₁, Measurable (g * ·)) [ν.IsMulLeftInvariant] (dom : Set G₁)
    (hdom : IsFundamentalDomain Γ dom ν) (P H : G₁ → ℝ≥0∞) (hH : ∀ γ ∈ Γ, ∀ g, H (γ * g) = H g)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (hP : ∀ᵐ g ∂ν.restrict dom, ∑' γ : Γ, P ((γ : G₁) * g) ≤ C) :
    ∫⁻ g, P g * H g ∂ν ≤ C * ∫⁻ g in dom, H g ∂ν := by
  haveI := measurableConstSMul_subgroup Γ hmul
  haveI := smulInvariant_subgroup Γ ν hmul
  calc ∫⁻ g, P g * H g ∂ν = ∑' γ : Γ, ∫⁻ g in dom, P (γ • g) * H (γ • g) ∂ν :=
        hdom.lintegral_eq_tsum'' _
    _ = ∑' γ : Γ, ∫⁻ g in dom, P ((γ : G₁) * g) * H g ∂ν := by
        congr 1; ext γ; congr 1; ext g
        rw [Subgroup.smul_def, smul_eq_mul, hH γ γ.2]
    _ ≤ ∫⁻ g in dom, ∑' γ : Γ, P ((γ : G₁) * g) * H g ∂ν := tsum_lintegral_le _ _
    _ = ∫⁻ g in dom, (∑' γ : Γ, P ((γ : G₁) * g)) * H g ∂ν := by
        simp_rw [ENNReal.tsum_mul_right]
    _ ≤ ∫⁻ g in dom, C * H g ∂ν := lintegral_mono_ae (hP.mono fun g hg => by gcongr)
    _ = C * ∫⁻ g in dom, H g ∂ν := lintegral_const_mul' _ _ hC
end GlobalTheory.FoldLe
