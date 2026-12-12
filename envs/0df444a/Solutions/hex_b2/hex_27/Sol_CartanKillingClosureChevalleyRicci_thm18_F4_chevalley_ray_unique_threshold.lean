-- Prove2me | solution 1 for CartanKillingClosureChevalleyRicci.thm18_F4_chevalley_ray_unique_threshold
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T05:29:23.221276+00:00
-- url     : https://prove2.me/submissions/b5cc8569-77f4-4604-b18a-707c3ee38344

import Mathlib
import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem solution (a b : Int) (ha : 0 ≤ a) (hb : 0 < b) :
    let ddp := 34000560 * (a ^ 2) + 14951790 * (a * b) + 1700550 * (b ^ 2)
    0 < ddp ∧
    (let q (u v : Int) := 2833380 * u ^ 4 + 2491965 * u ^ 3 * v + 850275 * u ^ 2 * v ^ 2
        - 496452 * u * v ^ 3 - 827072 * v ^ 4
     q 0 1 < 0 ∧ q 584205 1000000 < 0 ∧ q 584206 1000000 > 0 ∧ q 1 1 > 0) ∧
    (let ql (u v : Int) := 34980 * u ^ 4 - 47625 * u ^ 3 * v + 27470 * u ^ 2 * v ^ 2
        - 217469 * u * v ^ 3 - 624428 * v ^ 4
     ql 2752616 1000000 < 0 ∧ ql 2752617 1000000 > 0) := by
  intro ddp
  refine ⟨?_, ?_, ?_⟩
  · have := mul_nonneg ha hb.le
    have := sq_nonneg a
    have := sq_pos_of_pos hb
    simp only [ddp]; nlinarith
  · intro q
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [q] <;> norm_num
  · intro ql
    refine ⟨?_, ?_⟩ <;> simp only [ql] <;> norm_num
