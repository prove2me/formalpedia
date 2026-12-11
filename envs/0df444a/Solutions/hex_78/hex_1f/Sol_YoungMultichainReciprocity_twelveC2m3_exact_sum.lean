-- Prove2me | solution 1 for YoungMultichainReciprocity.twelveC2m3_exact_sum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T19:49:48.778102+00:00
-- url     : https://prove2.me/submissions/0b444de6-af15-4c6a-ab14-e938648d6575

import Definitions.hex_d5.hex_85.Def_YoungMultichainReciprocitySharp_95XA84
import Theorems.hex_d8.hex_cd.Thm_YoungMultichainReciprocity_m3Poly_step

open YoungMultichainReciprocity

theorem solution (n : Int) (q : Nat) :
    twelveC2m3 n q = m3Poly n (q : Int) := by
  induction q with
  | zero => simp [twelveC2m3, m3Poly]
  | succ r ih =>
    unfold twelveC2m3
    rw [ih]
    have hs : ((r + 1 : Nat) : Int) = (r : Int) + 1 := by omega
    rw [hs]
    have hstep := m3Poly_step n (r : Int)
    omega
