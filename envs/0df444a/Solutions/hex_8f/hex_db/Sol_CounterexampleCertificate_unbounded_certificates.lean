-- Prove2me | solution 1 for CounterexampleCertificate.unbounded_certificates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:53:42.214547+00:00
-- url     : https://prove2.me/submissions/870b62c5-6d0e-4bd2-9507-7bdf915da0d4

module
public import Mathlib
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Theorems.hex_f4.hex_17.Thm_CounterexampleCertificate_compression_excess

set_option autoImplicit true
@[expose] public section
public section
open CounterexampleCertificate
namespace CounterexampleCertificate
theorem _root_.solution (B : ℕ) :
    ∃ s : ℕ, B ≤ 3 * s ^ 2 + 7 ∧ 3 ≤ s ∧
      (4 / 3 : ℝ) * (3 * (s : ℝ) ^ 2 + 7) <
        4 * (s : ℝ) ^ 2 +
          ((114 * (s : ℝ) - 6) / (37 * (s : ℝ) - 1)) ^ 2 +
            6 / (37 * (s : ℝ) - 1) := by
  refine ⟨B + 3, ?_, ?_, ?_⟩
  · nlinarith [Nat.zero_le B, Nat.zero_le (B ^ 2)]
  · omega
  · apply compression_excess
    exact_mod_cast (show 3 ≤ B + 3 by omega)
end CounterexampleCertificate
