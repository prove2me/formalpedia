-- Prove2me | solution 2 for NazarovShcheglovaSharp.T56_stability_deficit_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:31:58.383015+00:00
-- url     : https://prove2.me/submissions/53b0ec2a-d310-4332-b638-709746ef933a

import Definitions.hex_9e.hex_2a.Def_NazarovShcheglovaSharp_9VGA5B

open NazarovShcheglovaSharp

theorem solution (N D I : Nat) (hth : N < D) (hI : 0 < I) :
    0 < (D - N) * I :=
  Nat.mul_pos (by omega) hI
