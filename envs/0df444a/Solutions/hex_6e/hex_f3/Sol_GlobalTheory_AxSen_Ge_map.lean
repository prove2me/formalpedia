-- Prove2me | solution 1 for GlobalTheory.AxSen.Ge.map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:51:58.430788+00:00
-- url     : https://prove2.me/submissions/228e5426-d177-4f74-a832-ab6d9d22377a

import Mathlib
import Definitions.hex_c6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeNatCastIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AxSen
variable {K : Type} [Field K]
variable {A : ValuationSubring K} {ϖ : K}
variable {K : Type} [Field K]
variable {A : ValuationSubring K} {ϖ : K}
namespace GlobalTheory.AxSen
namespace _root_.GlobalTheory.AxSen.Ge
theorem _root_.solution (h0 : ϖ ≠ 0) (f : K →+* K)
    (hf : ∀ x ∈ A, f x ∈ A) (hϖ : f ϖ = ϖ) {w : K} {q : ℚ}
    (h : _root_.GlobalTheory.AxSen.Ge A ϖ w q) : _root_.GlobalTheory.AxSen.Ge A ϖ (f w) q := by
  intro a b hb hab
  have hv : A.valuation ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 h0
  have h₁ := h a b hb hab
  have hpos : 0 < A.valuation ϖ ^ a := zero_lt_iff.2 (zpow_ne_zero a hv)
  rw [← div_le_one₀ hpos, ← map_pow, ← map_zpow₀, ← map_div₀,
    ValuationSubring.valuation_le_one_iff] at h₁ ⊢
  have := hf _ h₁
  rwa [map_div₀, map_pow, map_zpow₀, hϖ] at this
end _root_.GlobalTheory.AxSen.Ge
end GlobalTheory.AxSen
