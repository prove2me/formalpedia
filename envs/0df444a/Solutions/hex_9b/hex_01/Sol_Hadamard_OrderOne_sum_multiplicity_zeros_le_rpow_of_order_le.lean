-- Prove2me | solution 1 for Hadamard.OrderOne.sum_multiplicity_zeros_le_rpow_of_order_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:50:27.226657+00:00
-- url     : https://prove2.me/submissions/15c94dfd-9b1a-4d77-8ce3-9bdc3af56575

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_d6.hex_2d.Def_Hadamard_OrderOne_CofiniteControl
import Definitions.hex_b3.hex_9b.Def_Hadamard_OrderOne_ZeroCountingBounds
import Definitions.hex_c3.hex_7d.Def_Hadamard_OrderOne_TailEstimates
import Theorems.hex_38.hex_38.Thm_Hadamard_OrderOne_mem_zerosBallFinset_iff
import Theorems.hex_83.hex_ee.Thm_Hadamard_OrderOne_card_zerosBallFinset
import Theorems.hex_fb.hex_2d.Thm_Hadamard_OrderOne_sum_multiplicity_zeros_le_of_order_le
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero


attribute [local simp] Hadamard.OrderOne.mem_zerosBallFinset_iff
attribute [local simp] Hadamard.OrderOne.card_zerosBallFinset

set_option autoImplicit false
open scoped BigOperators
set_option linter.style.longFile 1700
open Hadamard
open Hadamard.OrderOne
open Real
namespace Hadamard.OrderOne
theorem _root_.solution
    {f : ℂ → ℂ} (hf_entire : Differentiable ℂ f)
    (hf_finite : hasFiniteOrder f) {lam : ℝ} (hf_order_le : order f ≤ lam)
    (hlam_nonneg : 0 ≤ lam)
    (Z : ZeroSet f) [Countable Z.Zero]
    (h_zeros_only : ∀ s : ℂ, f s = 0 ↔ ∃ ρ : Z.Zero, s = Z.z ρ)
    (h_inj : Function.Injective Z.z)
    (h_z_ne_zero : ∀ ρ : Z.Zero, Z.z ρ ≠ 0) :
    ∀ ε : ℝ, 0 < ε →
      ∃ R₀ C : ℝ, 0 ≤ C ∧
        ∀ r : ℝ, R₀ ≤ r →
          (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0) ≤
            C * r ^ (lam + ε) := by
  intro ε hε
  obtain ⟨R₁, hR₁⟩ :=
    OrderOne.sum_multiplicity_zeros_le_of_order_le (f := f) hf_entire hf_finite hf_order_le Z
      h_zeros_only h_inj h_z_ne_zero ε hε
  have hlog2_pos : 0 < Real.log 2 := by
    simpa using Real.log_pos (by norm_num : (1 : ℝ) < 2)
  let C : ℝ := ((2 : ℝ) ^ (lam + ε) + |Real.log ‖f 0‖|) / Real.log 2
  refine ⟨max R₁ 1, C, ?_, ?_⟩
  · have hC_nonneg : 0 ≤ (2 : ℝ) ^ (lam + ε) + |Real.log ‖f 0‖| := by
      have hpow : 0 ≤ (2 : ℝ) ^ (lam + ε) := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
      exact add_nonneg hpow (abs_nonneg _)
    exact div_nonneg hC_nonneg (le_of_lt hlog2_pos)
  intro r hr
  have hr_ge_R1 : R₁ ≤ r := le_trans (le_max_left _ _) hr
  have hr_ge1 : (1 : ℝ) ≤ r := le_trans (le_max_right _ _) hr
  have hr_nonneg : 0 ≤ r := le_trans (by norm_num : (0 : ℝ) ≤ 1) hr_ge1
  have hcount := hR₁ r hr_ge_R1
  have hnum_le :
      (2 * r) ^ (lam + ε) - Real.log ‖f 0‖
        ≤ (2 * r) ^ (lam + ε) + |Real.log ‖f 0‖| := by
    have : -Real.log ‖f 0‖ ≤ |Real.log ‖f 0‖| := by
      simpa using (neg_le_abs (Real.log ‖f 0‖))
    linarith
  have hcount' :
      (∑ᶠ ρ : Z.Zero, if ‖Z.z ρ‖ ≤ r then (analyticOrderNatAt f (Z.z ρ) : ℝ) else 0)
        ≤ ((2 * r) ^ (lam + ε) + |Real.log ‖f 0‖|) / Real.log 2 := by
    have hfrac_le :
        ((2 * r) ^ (lam + ε) - Real.log ‖f 0‖) / Real.log 2
          ≤ ((2 * r) ^ (lam + ε) + |Real.log ‖f 0‖|) / Real.log 2 :=
      div_le_div_of_nonneg_right hnum_le (le_of_lt hlog2_pos)
    exact le_trans hcount hfrac_le
  have hlam_eps_nonneg : (0 : ℝ) ≤ lam + ε := add_nonneg hlam_nonneg (le_of_lt hε)
  have hrpow_ge1 : (1 : ℝ) ≤ r ^ (lam + ε) :=
    Real.one_le_rpow hr_ge1 hlam_eps_nonneg
  have hmul_rpow :
      (2 * r) ^ (lam + ε) =
        (2 : ℝ) ^ (lam + ε) * r ^ (lam + ε) := by
    simpa using
      (Real.mul_rpow (x := (2 : ℝ)) (y := r) (by norm_num : (0 : ℝ) ≤ (2 : ℝ)) hr_nonneg
        (z := lam + ε))
  have hnum2 :
      (2 * r) ^ (lam + ε) + |Real.log ‖f 0‖|
        ≤ ((2 : ℝ) ^ (lam + ε) + |Real.log ‖f 0‖|) * r ^ (lam + ε) := by
    have habs_mul : |Real.log ‖f 0‖| ≤ |Real.log ‖f 0‖| * r ^ (lam + ε) :=
      le_mul_of_one_le_right (abs_nonneg _) hrpow_ge1
    calc
      (2 * r) ^ (lam + ε) + |Real.log ‖f 0‖|
          = (2 : ℝ) ^ (lam + ε) * r ^ (lam + ε) + |Real.log ‖f 0‖| := by
              simp [hmul_rpow]
      _ ≤ (2 : ℝ) ^ (lam + ε) * r ^ (lam + ε) + |Real.log ‖f 0‖| * r ^ (lam + ε) := by
              gcongr
      _ = ((2 : ℝ) ^ (lam + ε) + |Real.log ‖f 0‖|) * r ^ (lam + ε) := by
              ring
  have hfrac2 :
      ((2 * r) ^ (lam + ε) + |Real.log ‖f 0‖|) / Real.log 2
        ≤ (((2 : ℝ) ^ (lam + ε) + |Real.log ‖f 0‖|) / Real.log 2) * r ^ (lam + ε) := by
    have := div_le_div_of_nonneg_right hnum2 (le_of_lt hlog2_pos)
    simpa [div_mul_eq_mul_div, mul_assoc] using this
  have := le_trans hcount' hfrac2
  simpa [C, mul_assoc] using this
end Hadamard.OrderOne
