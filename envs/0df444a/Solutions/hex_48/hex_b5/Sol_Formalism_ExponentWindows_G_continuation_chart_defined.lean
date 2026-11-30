-- Prove2me | solution 1 for Formalism.ExponentWindows.G.continuation_chart_defined
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:32:46.576489+00:00
-- url     : https://prove2.me/submissions/9badcfa8-b250-45ea-bbbb-6abef8fb851c

import Mathlib
import Definitions.hex_13.hex_82.Def_Formalism_DistinguishedUnitIdeals_ExistsConstOfInvariantMod
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Theorems.hex_38.hex_66.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_eval_PP
import Theorems.hex_c7.hex_25.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_sub
import Theorems.hex_d4.hex_1b.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_cst_zero
import Theorems.hex_5c.hex_a2.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_cf_cst_ne
import Theorems.hex_00.hex_f6.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_mem_Xi
import Theorems.hex_72.hex_90.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_inv_zero
import Theorems.hex_f1.hex_70.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_polynomial_action_coeff_mem
import Theorems.hex_4c.hex_ee.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_polynomial_action_constant_coeff
import Theorems.hex_f8.hex_af.Thm_Formalism_ExponentWindows_G_SlopeTestRemainingChoices_trace_sum_descends_to_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
namespace Formalism.ExponentWindows.G
theorem _root_.solution : KillingPolyConst := by
  intro LL Ks Δ D _ _ _ _ _ _ Lev ℓ s E hℓ h1 hd hE JS X X' hI f hf
  have hN : ((ℓ ^ E : ℕ) : LL) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hℓ E).ne'
  refine ⟨fun hinv => ?_, fun h0 => ?_⟩
  · obtain ⟨d0, hd0, hsum⟩ := trace_sum_descends_to_base Lev ℓ s E h1 hd hE (X 0) (cf f 0) ((mem_Xi.mp hf) 0)
      (fun j => inv_zero Lev f hinv j)
    refine ⟨((ℓ ^ E : ℕ) : LL)⁻¹ • d0, (X 0).smul_mem _ hd0, ?_, ?_⟩
    · rw [hsum, ← TensorProduct.tmul_smul, smul_smul, mul_inv_cancel₀ hN, one_smul]
    · rw [mem_Xi]
      intro i
      rw [cf_sub]
      by_cases hi : i = 0
      · subst hi
        have e : (PPoly Lev.u ℓ E JS).eval 1 • (((ℓ ^ E : ℕ) : LL)⁻¹ • d0) =
            (∏ i ∈ JS.erase 0, (1 - ((Lev.u ^ (i * ((ℓ ^ E : ℕ) : ℤ)) : LLˣ) : LL))) • d0 := by
          rw [eval_PP, smul_smul, mul_assoc, mul_inv_cancel₀ hN, mul_one]
        rw [polynomial_action_constant_coeff Lev ℓ s E h1 hE JS f, hsum, cf_cst_zero, e, TensorProduct.tmul_smul, sub_self]
        exact Submodule.zero_mem _
      · rw [cf_cst_ne _ hi, sub_zero]
        exact polynomial_action_coeff_mem Lev ℓ s E h1 hE JS X X' hI f hf i (Or.inl hi)
  · rw [mem_Xi]
    intro i
    exact polynomial_action_coeff_mem Lev ℓ s E h1 hE JS X X' hI f hf i (Or.inr h0)
end Formalism.ExponentWindows.G
