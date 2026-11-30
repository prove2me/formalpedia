-- Prove2me | solution 1 for Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:25:48.286365+00:00
-- url     : https://prove2.me/submissions/b8ea1acc-852e-4162-a8c2-600e49f3e585

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Data.Finset.Max
import Mathlib.Order.Filter.AtTopBot.Basic
import Definitions.hex_c3.hex_7d.Def_Hadamard_OrderOne_TailEstimates
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open scoped BigOperators
open Hadamard
open Complex Filter Metric MeromorphicOn Real
open Hadamard.OrderOne
namespace Hadamard.OrderOne
theorem _root_.solution
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0)
    (n : ℕ) (ρ : Z.Zero) :
    ρ ∈ zerosBallFinset_of_entire (hf_entire := hf_entire) (Z := Z) (h_zeros_only := h_zeros_only)
          (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero) n ↔
      ‖Z.z ρ‖ ≤ (2 : ℝ) ^ n := by
  classical
  simp [zerosBallFinset_of_entire]
end Hadamard.OrderOne
