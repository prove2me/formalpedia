-- Prove2me | solution 1 for CounterexampleCertificate.excess_numerator_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:56.490691+00:00
-- url     : https://prove2.me/submissions/0369c8da-d4c5-4af1-87ee-213c6d429f19

module
public import Mathlib
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate

set_option autoImplicit true
@[expose] public section
public section
open CounterexampleCertificate
namespace CounterexampleCertificate
theorem _root_.solution (s : ℝ) (hs : 3 ≤ s) :
    0 < 656 * s ^ 2 - 1366 * s + 62 := by
  have h₁ : 0 ≤ 656 * (s - 3) ^ 2 := by positivity
  have h₂ : 0 ≤ 2570 * (s - 3) := by
    have : 0 ≤ s - 3 := by linarith
    positivity
  nlinarith
end CounterexampleCertificate
