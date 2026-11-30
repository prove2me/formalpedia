-- Prove2me | solution 1 for VaidyaFarina.electric_boost
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-30T02:07:32.798997+00:00
-- url     : https://prove2.me/submissions/b0d6d135-f6bb-4d41-a1c7-054fd0e31ffe

import Mathlib
import Definitions.hex_60.hex_e3.Def_vf_defs

namespace VaidyaFarina

lemma crossA_sub_apply {A : Type*} [Ring A] [Algebra ℂ A]
    (a b c : Fin 3 → A) (i : Fin 3) :
    crossA (fun j => a j - b j) c i = crossA a c i - crossA b c i := by
  simp [crossA, sub_mul, Finset.sum_sub_distrib, smul_sub]

end VaidyaFarina

theorem solution (A : Type*) [Ring A] [Algebra ℂ A]
    (F vel H : Fin 3 → A) (v : Fin 3 → ℂ) :
    VaidyaFarina.elecOf F
      (fun i => vel i - algebraMap ℂ A (v i)) H =
    fun i =>
      VaidyaFarina.elecOf F vel H i +
        VaidyaFarina.crossA (fun j => algebraMap ℂ A (v j)) H i := by
  funext i
  simp [VaidyaFarina.elecOf]
  rw [VaidyaFarina.crossA_sub_apply]
  abel
