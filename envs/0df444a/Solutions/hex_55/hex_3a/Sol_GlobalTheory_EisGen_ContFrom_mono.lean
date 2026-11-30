-- Prove2me | solution 1 for GlobalTheory.EisGen.ContFrom.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:03:31.000593+00:00
-- url     : https://prove2.me/submissions/11fbb9a0-fc0e-40c7-9273-44e7cb74b059

import Mathlib
import Definitions.hex_7b.hex_97.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ContFromConst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open GlobalTheory GlobalTheory.EisGen
variable {G : Type} [TopologicalSpace G]
namespace GlobalTheory.EisGen
namespace ContFrom
theorem _root_.solution {ht : G → ℝ≥0} {σ₀ σ₁ : ℝ} {e : ℂ → G → ℂ} (h : ContFrom ht σ₀ e) (hσ : σ₀ ≤ σ₁) : ContFrom ht σ₁ e :=
  let ⟨Ei, h1, h2⟩ := h
  ⟨Ei, fun s hs => h1 s (hσ.trans_lt hs), h2⟩
end ContFrom
end GlobalTheory.EisGen
