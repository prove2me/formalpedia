-- Prove2me | solution 1 for N4Code.w6_flip35
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:06:05.786285+00:00
-- url     : https://prove2.me/submissions/faee588e-d89b-447d-9df6-1d8d3c3435e4

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_c1.hex_49.Thm_N4Code_linear_fiber_6
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    w_i (linearCode n3 n5 n6) 6 (flip35 y) = w_i (linearCode n3 n5 n6) 6 y := by
  let C := linearCode n3 n5 n6
  have hones : onesOn (fiber C 6) (flip35 y) = onesOn (fiber C 6) y := by
    ext t
    constructor
    · intro ht
      have htC : t ∈ fiber C 6 := (Finset.mem_filter.mp ht).1
      have ht6 : n3 + n5 ≤ t.val := by
        have hmem : t ∈ (Finset.univ.filter fun t : Fin (n3 + n5 + n6) => n3 + n5 ≤ t.val) := by
          simpa [C, linear_fiber_6] using htC
        exact (Finset.mem_filter.mp hmem).2
      have hnot : ¬ t.val < n3 + n5 := by omega
      have hy : y t = true := by
        have hflip : flip35 y t = true := (Finset.mem_filter.mp ht).2
        simp [flip35, hnot] at hflip
        exact hflip
      exact Finset.mem_filter.mpr ⟨htC, hy⟩
    · intro ht
      have htC : t ∈ fiber C 6 := (Finset.mem_filter.mp ht).1
      have ht6 : n3 + n5 ≤ t.val := by
        have hmem : t ∈ (Finset.univ.filter fun t : Fin (n3 + n5 + n6) => n3 + n5 ≤ t.val) := by
          simpa [C, linear_fiber_6] using htC
        exact (Finset.mem_filter.mp hmem).2
      have hnot : ¬ t.val < n3 + n5 := by omega
      have hy : y t = true := (Finset.mem_filter.mp ht).2
      exact Finset.mem_filter.mpr ⟨htC, by simp [flip35, hnot, hy]⟩
  rw [w_i_eq_card_onesOn, w_i_eq_card_onesOn, hones]
end N4Code
