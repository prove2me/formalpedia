-- Prove2me | solution 1 for GlobalTheory.TorRef.isStrict_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T04:11:04.283751+00:00
-- url     : https://prove2.me/submissions/55d951af-d05a-4c96-b2f1-ec53cdf63b09

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineInvariantFan
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RefinementHolds
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_4f.hex_b6.Thm_GlobalTheory_PolFan_CarDim_Tw_TwEval_evalZ
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ShFam
open GlobalTheory GlobalTheory.TorRef
variable {O : Type} [CommRing O]
variable (φ : InvFun O) {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
variable {φ}
namespace GlobalTheory.TorRef
theorem _root_.solution (bar : O → O) {φ₁ φ₂ : InvFun O} {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}
    (he : ∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → φ₁.evalZ β = φ₂.evalZ β)
    (hm : ∀ i, γ i ∈ balForms bar X) (hn : ∀ i y, 0 ≤ γ i y y) (h : GlobalTheory.PolFan.IsStrict bar φ₁ γ) : GlobalTheory.PolFan.IsStrict bar φ₂ γ := by
  obtain ⟨N, ℓ, hN, h1, h2, h3⟩ := h
  refine ⟨N, ℓ, hN, fun i => by rw [← he _ (hm i) (hn i)]; exact h1 i, fun β hβ hp => ?_, fun β hβ hp hq => ?_⟩
  · rw [← he β hβ hp]; exact h2 β hβ hp
  · rw [← he β hβ hp] at hq; exact h3 β hβ hp hq
end GlobalTheory.TorRef
