-- Prove2me | solution 1 for GlobalTheory.T.markedFormIndicatorValue_invariant_hostFixingAut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:02:01.00476+00:00
-- url     : https://prove2.me/submissions/4cae097f-6c9b-4d63-b79c-de29e40fe5fa

import Mathlib
import Definitions.hex_14.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedFormIndicatorValueInvariantHostFixingAut
import Mathlib
import Definitions.hex_d6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkValEqZeroOrOne
import Definitions.hex_50.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MarkedFormIndicatorValueInvariantHostFixingAutStatement
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolFan.Mark
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (ψ lab : InvFun (𝓞 E)) (i : ℕ), IsTwInv H ψ → IsTwInv H lab → ∀ σ : 𝓞 E ≃+* 𝓞 E, σ H.w0 = H.w0 → ∀ (n : ℕ) (B : (Fin n → 𝓞 E) → (Fin n → 𝓞 E) → ℝ), markVal H.bar ψ lab i n (fun a b => B (fun j => σ (a j)) (fun j => σ (b j))) = markVal H.bar ψ lab i n B := by
  first | exact @GlobalTheory.PolFan.Mark.markVal_twist | exact GlobalTheory.PolFan.Mark.markVal_twist | (intros; apply GlobalTheory.PolFan.Mark.markVal_twist <;> assumption)
end _root_.GlobalTheory.T
