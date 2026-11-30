-- Prove2me | solution 1 for GlobalTheory.UnfoldSemidirect.ae_zero_of_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:29:15.344237+00:00
-- url     : https://prove2.me/submissions/d64e4445-f7e1-41c1-b8e8-7f6beaece976

import Mathlib
import Definitions.hex_7b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOneStatement
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainUnfoldSubgroupStatement
import Definitions.hex_85.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCountable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.UnfoldSemidirect
namespace GlobalTheory.UnfoldSemidirect
theorem _root_.solution {N G₁ L Kt : Type} [MeasurableSpace N] [MeasurableSpace G₁]
    [MeasurableSpace L] [MeasurableSpace Kt] (μN : Measure N) (ν : Measure G₁) (μL : Measure L)
    (μK : Measure Kt) (h1 : SFinite μN) (h2 : SFinite ν) (h3 : SFinite μL)
    (Φ : N × G₁ × L × Kt → ENNReal) (hΦ : Measurable Φ)
    (h0 : ∫⁻ k, ∫⁻ l, ∫⁻ g₀, ∫⁻ n, Φ (n, g₀, l, k) ∂μN ∂ν ∂μL ∂μK = 0) :
    ∀ᵐ k ∂μK, ∀ᵐ l ∂μL, ∀ᵐ g₀ ∂ν, ∫⁻ n, Φ (n, g₀, l, k) ∂μN = 0 := by
  haveI := h1; haveI := h2; haveI := h3
  have m1 : Measurable (fun q : G₁ × L × Kt => ∫⁻ n, Φ (n, q) ∂μN) := hΦ.lintegral_prod_left'
  have m2 : Measurable (fun q : L × Kt => ∫⁻ g₀, ∫⁻ n, Φ (n, g₀, q) ∂μN ∂ν) :=
    m1.lintegral_prod_left'
  have m3 : Measurable (fun k : Kt => ∫⁻ l, ∫⁻ g₀, ∫⁻ n, Φ (n, g₀, l, k) ∂μN ∂ν ∂μL) :=
    m2.lintegral_prod_left'
  have hk := (lintegral_eq_zero_iff m3).1 h0
  filter_upwards [hk] with k hk
  have m2k : Measurable (fun l : L => ∫⁻ g₀, ∫⁻ n, Φ (n, g₀, l, k) ∂μN ∂ν) :=
    m2.comp (measurable_id.prodMk measurable_const)
  have hl := (lintegral_eq_zero_iff m2k).1 hk
  filter_upwards [hl] with l hl
  have m1kl : Measurable (fun g₀ : G₁ => ∫⁻ n, Φ (n, g₀, l, k) ∂μN) :=
    m1.comp (measurable_id.prodMk measurable_const)
  exact (lintegral_eq_zero_iff m1kl).1 hl
end GlobalTheory.UnfoldSemidirect
