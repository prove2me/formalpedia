-- Prove2me | solution 1 for ConjDurParseval.dft_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:21:21.112175+00:00
-- url     : https://prove2.me/submissions/bc539350-43f7-400c-9bd7-3e56115025f0

import Definitions.hex_99.hex_b1.Def_conj_dur2_parseval
namespace ConjDurParseval
end ConjDurParseval
open ConjDurParseval in
theorem solution (n : Nat) [NeZero n] (f : ZMod n → ℂ) : dft n f 0 = ∑ t : ZMod n, f t := by
  simp [dft]
