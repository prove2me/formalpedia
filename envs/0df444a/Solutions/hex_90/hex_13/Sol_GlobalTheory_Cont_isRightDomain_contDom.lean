-- Prove2me | solution 1 for GlobalTheory.Cont.isRightDomain_contDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:14:37.906566+00:00
-- url     : https://prove2.me/submissions/753998c9-06dc-4945-a6d2-f3e0d8139e7d

import Mathlib
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LaurentConstEqOfTendsto
import Definitions.hex_d0.hex_25.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EventuallyEqOfIsPreconnected
import Theorems.hex_17.hex_58.Thm_GlobalTheory_Cont_IsMerExt_subset_contDom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cont
open Filter Topology Set GlobalTheory.ThetaInner
variable {σ τ : ℝ} {U U' : Set ℂ} {h h' H H' : ℂ → ℂ} {s s₀ c c' : ℂ} {n : ℤ} {k : ℕ}
namespace GlobalTheory.Cont
theorem _root_.solution (hs : s₀ ∈ contDom h) : IsRightDomain (contDom h) := by
  obtain ⟨H, U, hsU, hU, hm, he⟩ := hs
  obtain ⟨σ, hσ⟩ := hU.1
  refine ⟨⟨σ, hσ.trans (IsMerExt.subset_contDom ⟨hU, hm, he⟩)⟩, fun s hs t ht => ?_⟩
  obtain ⟨H', U', hsU', hU', hm', he'⟩ := hs
  exact ⟨H', U', hU'.2 s hsU' t ht, hU', hm', he'⟩
end GlobalTheory.Cont
