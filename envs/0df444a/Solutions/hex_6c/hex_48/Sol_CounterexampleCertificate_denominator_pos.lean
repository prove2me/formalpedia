-- Prove2me | solution 1 for CounterexampleCertificate.denominator_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T02:51:47.800456+00:00
-- url     : https://prove2.me/submissions/32f252d0-3951-4245-b1b0-0995a456ca89

module
public import Mathlib
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate

set_option autoImplicit true
@[expose] public section
public section
open CounterexampleCertificate
namespace CounterexampleCertificate
theorem _root_.solution (s : ℝ) (hs : 3 ≤ s) : 0 < 37 * s - 1 := by
  linarith
end CounterexampleCertificate
