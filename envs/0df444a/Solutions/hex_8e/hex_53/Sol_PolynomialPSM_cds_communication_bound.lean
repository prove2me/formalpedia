-- Prove2me | solution 1 for PolynomialPSM.cds_communication_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T09:31:54.801198+00:00
-- url     : https://prove2.me/submissions/21ae5572-4969-4e51-a58e-ec46641ca5d3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_5e.hex_e1.Thm_PolynomialPSM_cds_stage_certificate_sound
import Theorems.hex_b0.hex_e0.Thm_PolynomialPSM_cds_stage_certificate_1333_5000

open PolynomialPSM

theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
      ∀ g : Bits n → Bits n → Bool, ∃ p : CDSProtocol n n, p.Valid g ∧
        ((p.aliceBits + p.bobBits : ℕ) : ℝ) ≤
          (C : ℝ) * (n : ℝ) ^ ((3.4668 : ℝ) + ε) := by
  have h := cds_stage_certificate_sound 1333 5000 (by decide) (by decide)
    cds_stage_certificate_1333_5000
  norm_num at h ⊢
  exact h
