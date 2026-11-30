-- Prove2me | solution 1 for LiCriterion.xi_weighted_genus_one_of_hadamard_order_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:59:12.967856+00:00
-- url     : https://prove2.me/submissions/4f00892b-503d-4e60-bf9f-9449a89f1932

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_88.hex_36.Def_Hadamard_OrderOne_SummabilityMultiplicity
import Definitions.hex_07.hex_7c.Def_Lc_LiCriterion_HadamardSummabilityBridge
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_4f.hex_74.Thm_Hadamard_OrderOne_mem_zerosBallFinset_of_entire_iff
import Theorems.hex_23.hex_04.Thm_Hadamard_OrderOne_summable_analyticOrderNatAt_div_norm_sq_of_order_le_one
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_bb.hex_d8.Thm_LiCriterion_xi_zeros_are_nontrivial_zeros
import Theorems.hex_fc.hex_ae.Thm_XiZeros_xi_zeros_are_nontrivial_zeros
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Complex
open scoped Topology
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hfinite : Hadamard.hasFiniteOrder riemannXi)
    (horder : Hadamard.order riemannXi ≤ 1) :
    Summable (fun ρ : NontrivialZero =>
      (analyticOrderNatAt riemannXi ρ.val : ℝ) / ‖ρ.val‖ ^ 2) := by
  let Z : Hadamard.ZeroSet riemannXi := xiZeroSet
  have : Countable Z.Zero := by
    dsimp [Z, xiZeroSet]
    infer_instance
  have h_zeros_only : ∀ s : ℂ, riemannXi s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ := by
    intro s
    simpa [Z, xiZeroSet] using (xi_zeros_are_nontrivial_zeros (s := s))
  have h_inj : Function.Injective Z.z := by
    intro ρ ρ' h
    exact Subtype.ext h
  have h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0 := by
    intro ρ
    simpa [Z, xiZeroSet] using ρ.ne_zero
  have hsum_mult :
      Summable
        (fun ρ : Z.Zero => (analyticOrderNatAt riemannXi (Z.z ρ) : ℝ) / ‖Z.z ρ‖ ^ 2) :=
    Hadamard.OrderOne.summable_analyticOrderNatAt_div_norm_sq_of_order_le_one
      (f := riemannXi) (hf_entire := xi_entire) (hf_finite := hfinite) (hf_order_le := horder)
      (Z := Z) (h_zeros_only := h_zeros_only) (h_inj := h_inj) (h_z_ne_zero := h_z_ne_zero)
  simpa [Z, xiZeroSet] using hsum_mult
end LiCriterion
