-- Prove2me | solution 1 for GlobalTheory.DetInv.detData_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:53:43.371505+00:00
-- url     : https://prove2.me/submissions/2c0675c3-b9c1-499f-81db-26076acdf649

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_13.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantElementProduct
import Theorems.hex_bc.hex_cc.Thm_GlobalTheory_DetInv_lead_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv
namespace GlobalTheory.DetInv
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] (C : Type) [Field C] [Algebra O C] (ε : PreTilt O p) (Λ : Type) [CommRing Λ] [Algebra ℤ_[p] Λ] (ψ : RL p O Λ →+* RL p O Λ) (N N' : ℕ) (Δ Δ' : RL p O Λ) (a a' : (Λ →+* O) → ℕ) (c c' : (Λ →+* O) → C), IsDetElt ε ψ N Δ → IsDetElt ε ψ N' Δ' → HasOrders C ε N Δ a c → HasOrders C ε N' Δ' a' c' → IsDetElt ε ψ (N + N') (Δ * Δ') ∧ HasOrders C ε (N + N') (Δ * Δ') (a + a') (c * c') := by
  intro p _ O _ _ _ C _ _ ε Λ _ _ ψ N N' Δ Δ' a a' c c' h1 h2 h3 h4
  obtain ⟨hd, g, hg, hgd⟩ := h1
  obtain ⟨hd', g', hg', hgd'⟩ := h2
  refine ⟨⟨?_, g * g', ?_, ?_⟩, ?_⟩
  · rw [pow_add]; exact mul_dvd_mul hd hd'
  · rw [map_mul]
    calc Δ * Δ' = (g * ψ Δ) * (g' * ψ Δ') := by rw [← hg, ← hg']
      _ = g * g' * (ψ Δ * ψ Δ') := by ring
  · rw [pow_add]; exact mul_dvd_mul hgd hgd'
  · intro σ f hf
    obtain ⟨ha, hc, hl⟩ := h3 σ f hf
    obtain ⟨ha', hc', hl'⟩ := h4 σ f hf
    refine ⟨?_, ?_, ?_⟩
    · simp only [Pi.add_apply]; omega
    · simp only [Pi.mul_apply]; exact mul_ne_zero hc hc'
    · simpa only [Pi.add_apply, Pi.mul_apply] using lead_mul _ _ _ _ _ _ _ _ hl hl'
end GlobalTheory.DetInv
