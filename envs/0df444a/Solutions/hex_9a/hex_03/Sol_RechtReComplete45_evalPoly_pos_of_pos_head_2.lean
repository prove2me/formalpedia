-- Prove2me | solution 2 for RechtReComplete45.evalPoly_pos_of_pos_head
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T21:02:30.853892+00:00
-- url     : https://prove2.me/submissions/cdaa5df0-2d0c-43b1-aa80-5279ae7ed13b

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (a : Int) (rest : List Int) (y : Int) (hy : y ≥ 0)
    (ha : a > 0) (hrest : ∀ c ∈ rest, c ≥ 0) : evalPoly (a :: rest) y > 0 := by
  have H : ∀ cs : List Int, (∀ c ∈ cs, c ≥ 0) → evalPoly cs y ≥ 0 := by
    intro cs hcs
    induction cs with
    | nil => simp [evalPoly]
    | cons a rest ih =>
      simp only [evalPoly]
      have ha := hcs a (List.mem_cons_self ..)
      have hr := ih (fun c hc => hcs c (List.mem_cons_of_mem _ hc))
      have := Int.mul_nonneg hy hr
      omega
  simp only [evalPoly]
  have := Int.mul_nonneg hy (H rest hrest)
  omega
