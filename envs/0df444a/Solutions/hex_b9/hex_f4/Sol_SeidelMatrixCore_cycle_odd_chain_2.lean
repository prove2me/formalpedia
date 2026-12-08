-- Prove2me | solution 1 for SeidelMatrixCore.cycle_odd_chain_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:13:10.436472+00:00
-- url     : https://prove2.me/submissions/989a6878-4172-43bb-8a32-e35d6e1a4236

import Definitions.hex_c3.hex_6d.Def_SeidelMatrixSNFCore_9BRRB1

open SeidelMatrixCore

theorem solution (d z f : Nat) (hd : d ∣ f) :
    z ∣ (f * z) / Nat.gcd d z := by
  have hg : Nat.gcd d z ∣ f := Nat.dvd_trans (Nat.gcd_dvd_left d z) hd
  have hrew : (f * z) / Nat.gcd d z = (f / Nat.gcd d z) * z := by
    rw [Nat.mul_comm f z, Nat.mul_div_assoc z hg, Nat.mul_comm]
  rw [hrew]
  exact Nat.dvd_mul_left z _
