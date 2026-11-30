-- Prove2me | solution 1 for LateralTheory.Q.SFewOfCut.res_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:49:48.737143+00:00
-- url     : https://prove2.me/submissions/ce47bb4e-7a35-437c-af22-98d6a40735ae

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_bc.hex_75.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SFewOfCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain UpperTheory.V.KL UpperTheory.V.ZK
open LateralTheory LateralTheory.Q LateralTheory.Q.SFewOfCut
variable {F : Type} [Field F] {k : Type} [Field k] {r : 𝓞 F →+* k}
namespace LateralTheory.Q.SFewOfCut
theorem _root_.solution {α : Fˣ} {u : kˣ} (h : Res r α u) : Res r α⁻¹ u⁻¹ := by
  obtain ⟨a, b, hb, h1, h2⟩ := h
  refine ⟨b, a, by rw [h2]; exact mul_ne_zero u.ne_zero hb, ?_, ?_⟩
  · rw [← h1, Units.inv_mul_cancel_left]
  · rw [h2, Units.inv_mul_cancel_left]
end LateralTheory.Q.SFewOfCut
