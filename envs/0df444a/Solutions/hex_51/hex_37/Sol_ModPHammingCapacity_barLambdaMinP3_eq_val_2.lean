-- Prove2me | solution 2 for ModPHammingCapacity.barLambdaMinP3_eq_val
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:58:37.326042+00:00
-- url     : https://prove2.me/submissions/336ea2b1-b5d2-416c-ac84-b68fdc198fbb

import Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
import Theorems.hex_ef.hex_f8.Thm_ModPHammingCapacity_barLambdaMinAux_le
import Theorems.hex_ff.hex_bf.Thm_ModPHammingCapacity_barLambdaMinAux_mem

open ModPHammingCapacity

theorem solution (n : Nat) (val : Int) (kstar : Nat)
    (hk1 : 1 ≤ kstar) (hkn : kstar ≤ n) (hval : barLambdaP3 n kstar = val)
    (hge : ∀ k : Nat, 1 ≤ k → k ≤ n → val ≤ barLambdaP3 n k) :
    barLambdaMinP3 n = val := by
  have h1 : barLambdaMinP3 n ≤ val := by
    rw [← hval]; exact barLambdaMinAux_le n n kstar hk1 hkn
  obtain ⟨k0, hk01, hk0n, hk0eq⟩ := barLambdaMinAux_mem n n (by omega)
  have h2 : val ≤ barLambdaMinP3 n := by
    unfold barLambdaMinP3; rw [hk0eq]; exact hge k0 hk01 hk0n
  omega
