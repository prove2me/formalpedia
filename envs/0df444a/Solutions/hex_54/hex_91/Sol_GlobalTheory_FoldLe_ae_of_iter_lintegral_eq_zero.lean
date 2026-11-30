-- Prove2me | solution 1 for GlobalTheory.FoldLe.ae_of_iter_lintegral_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:46:08.410029+00:00
-- url     : https://prove2.me/submissions/8f489011-b7cc-43ea-819d-0c5e373a2414

import Mathlib
import Definitions.hex_eb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegral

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
theorem _root_.solution {N G₁ L Kt : Type} [MeasurableSpace N] [MeasurableSpace G₁]
    [MeasurableSpace L] [MeasurableSpace Kt]
    (μN : Measure N) (ν : Measure G₁) (μL : Measure L) (μK : Measure Kt)
    [SFinite μN] [SFinite ν] [SFinite μL]
    (F : N × G₁ × L × Kt → ℝ≥0∞) (hF : Measurable F)
    (h0 : ∫⁻ k, ∫⁻ l, ∫⁻ g₀, ∫⁻ n, F (n, g₀, l, k) ∂μN ∂ν ∂μL ∂μK = 0) :
    ∀ᵐ k ∂μK, ∀ᵐ l ∂μL, ∀ᵐ g₀ ∂ν, ∀ᵐ n ∂μN, F (n, g₀, l, k) = 0 := by
  have h1 : Measurable fun y : G₁ × L × Kt => ∫⁻ n, F (n, y) ∂μN := hF.lintegral_prod_left'
  have h2 : Measurable fun y : L × Kt => ∫⁻ g₀, ∫⁻ n, F (n, g₀, y) ∂μN ∂ν :=
    h1.lintegral_prod_left'
  have h3 : Measurable fun k : Kt => ∫⁻ l, ∫⁻ g₀, ∫⁻ n, F (n, g₀, l, k) ∂μN ∂ν ∂μL :=
    h2.lintegral_prod_left'
  have e3 := (lintegral_eq_zero_iff h3).1 h0
  filter_upwards [e3] with k hk
  have hk' : ∫⁻ l, ∫⁻ g₀, ∫⁻ n, F (n, g₀, l, k) ∂μN ∂ν ∂μL = 0 := hk
  have e2 := (lintegral_eq_zero_iff (h2.comp measurable_prodMk_right)).1 hk'
  filter_upwards [e2] with l hl
  have hl' : ∫⁻ g₀, ∫⁻ n, F (n, g₀, l, k) ∂μN ∂ν = 0 := hl
  have e1 := (lintegral_eq_zero_iff (h1.comp measurable_prodMk_right)).1 hl'
  filter_upwards [e1] with g₀ hg
  have hg' : ∫⁻ n, F (n, g₀, l, k) ∂μN = 0 := hg
  have e0 := (lintegral_eq_zero_iff (hF.comp measurable_prodMk_right)).1 hg'
  filter_upwards [e0] with n hn
  exact hn
end GlobalTheory.FoldLe
