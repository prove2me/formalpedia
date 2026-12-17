-- Prove2me | solution 2 for PolynomialPSM.cds_communication_bound
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T06:44:30.31348+00:00
-- url     : https://prove2.me/submissions/a0025908-3ae0-49e1-a81b-187b4c4fcaaf

import Theorems.hex_66.hex_2e.Thm_PolynomialPSM_cds_communication_3288

open PolynomialPSM
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! The exponent in the published CDS communication bound is monotone: a protocol family that
meets `C * n ^ (r + ε)` for the smaller published exponent `r = 3.288` also meets the bound for
any larger exponent, because the base `n` is at least one.  No new protocol is constructed. -/

theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∀ g : Bits n → Bits n → Bool, ∃ p : CDSProtocol n n, p.Valid g ∧
        ((p.aliceBits + p.bobBits : ℕ) : ℝ) ≤
          (C : ℝ) * (n : ℝ) ^ ((3.4668 : ℝ) + ε) := by
  intro ε hε
  obtain ⟨C, hC⟩ := cds_communication_3288 ε hε
  refine ⟨C, fun n hn g => ?_⟩
  obtain ⟨p, hvalid, hbound⟩ := hC n hn g
  refine ⟨p, hvalid, hbound.trans ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hexp : (3.288 : ℝ) + ε ≤ (3.4668 : ℝ) + ε := by norm_num
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hn1 hexp) (by positivity)
