-- Prove2me | solution 1 for Nikodym.LowerBound.slice_downClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:36:06.22915+00:00
-- url     : https://prove2.me/submissions/7d173b01-da1e-4066-a2c8-b4a2ac5b352d

import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_bb.hex_45.Def_Nikodym_LowerBound_Algebra_HilbertPolynomial
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset Polynomial Filter
variable {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {S : Set (Fin (N + 1) → ℕ)}
    (hS : ∀ α ∈ S, ∀ β : Fin (N + 1) → ℕ, (∀ i, β i ≤ α i) → β ∈ S) (j : ℕ) :
    ∀ a ∈ slice S j, ∀ b : Fin N → ℕ, (∀ i, b i ≤ a i) → b ∈ slice S j := by
  intro a ha b hb
  refine hS _ ha _ fun i ↦ ?_
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp only [Fin.snoc_last, le_refl]
  · simpa only [Fin.snoc_castSucc] using hb i
end Nikodym.LowerBound
