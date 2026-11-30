-- Prove2me | solution 1 for LiCriterion.xi_hadamard_factorization_with_multiplicity_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:09:17.215028+00:00
-- url     : https://prove2.me/submissions/0c504c3f-1feb-4d72-9ea9-dda57445666a

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_3b.hex_92.Def_Hadamard_General
import Definitions.hex_d7.hex_8b.Def_Lc_LiCriterion_HadamardBridge
import Theorems.hex_1b.hex_19.Thm_LiCriterion_xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity
import Theorems.hex_05.hex_24.Thm_Hadamard_General_hadamard_factorization_general
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_4f.hex_74.Thm_Hadamard_OrderOne_mem_zerosBallFinset_of_entire_iff
import Theorems.hex_fa.hex_25.Thm_Hadamard_ZeroSetMultiplicity_zWithMultiplicity_mk
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_9a.hex_4d.Thm_LiCriterion_NontrivialZero_ne_zero
import Theorems.hex_bb.hex_d8.Thm_LiCriterion_xi_zeros_are_nontrivial_zeros
import Theorems.hex_fc.hex_ae.Thm_XiZeros_xi_zeros_are_nontrivial_zeros
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_of_entire_iff
attribute [local simp] Hadamard.ZeroSetMultiplicity.zWithMultiplicity_mk
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


attribute [local simp] LiCriterion.xiMultiplicityE1Prod_eq_xiE1ProdWithMultiplicity

set_option autoImplicit false
open Complex
open LiCriterion
namespace LiCriterion
theorem _root_.solution
    (hfinite : Hadamard.hasFiniteOrder riemannXi)
    (horder : Hadamard.order riemannXi ≤ 1) :
    ∃ g : Polynomial ℂ,
      g.natDegree ≤ 1 ∧
      ∀ s : ℂ,
        riemannXi s =
          Complex.exp (g.eval s) *
            Hadamard.canonicalProductZeroSetMultiplicityRank xiZeroSetMultiplicity 1 s := by
  have h_zeros_only :
      ∀ s : ℂ,
        riemannXi s = 0 ↔ ∃ ρ : xiZeroSetMultiplicity.Zero, s = xiZeroSetMultiplicity.z ρ := by
    intro s
    simpa [xiZeroSetMultiplicity] using (xi_zeros_are_nontrivial_zeros (s := s))
  have h_inj : Function.Injective xiZeroSetMultiplicity.z := by
    intro ρ ρ' h
    exact Subtype.ext h
  have h_z_ne_zero : ∀ ρ : xiZeroSetMultiplicity.Zero, xiZeroSetMultiplicity.z ρ ≠ 0 := by
    intro ρ
    exact ρ.ne_zero
  have h_mult :
      ∀ ρ : xiZeroSetMultiplicity.Zero,
        analyticOrderNatAt riemannXi (xiZeroSetMultiplicity.z ρ) =
          xiZeroSetMultiplicity.mult ρ := by
    intro ρ
    rfl
  simpa using
    (Hadamard.hadamard_factorization_general
      (f := riemannXi)
      (hf_entire := xi_entire)
      (hf_finite := hfinite)
      (lam := 1)
      (hlam := by positivity)
      (hf_order_le := horder)
      (Z := xiZeroSetMultiplicity)
      (h_zeros_only := h_zeros_only)
      (h_inj := h_inj)
      (h_z_ne_zero := h_z_ne_zero)
      (h_mult := h_mult))
end LiCriterion
