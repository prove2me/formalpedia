-- Prove2me | solution 1 for RechtReComplete45.evalPoly_pos_of_pos_head
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T21:02:16.269872+00:00
-- url     : https://prove2.me/submissions/b03c044e-02c7-4f3c-b768-1d2483ac5046

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open RechtReComplete45

theorem solution (a : Int) (rest : List Int) (y : Int) (hy : y ≥ 0)
    (ha : a > 0) (hrest : ∀ c ∈ rest, c ≥ 0) : evalPoly (a :: rest) y > 0 := by
  have : ∀ (cs : List Int), (∀ c ∈ cs, c ≥ 0) → evalPoly cs y ≥ 0 := by
    intro cs
    induction cs with
    | nil => intro _; simp [evalPoly]
    | cons a rest ih =>
      intro hcs
      have h1 : a ≥ 0 := hcs a (by simp)
      have h2 := ih (fun c hc => hcs c (by simp [hc]))
      simp only [evalPoly]
      nlinarith [mul_nonneg hy h2]
  have h2 := this rest hrest
  simp only [evalPoly]
  nlinarith [mul_nonneg hy h2]
