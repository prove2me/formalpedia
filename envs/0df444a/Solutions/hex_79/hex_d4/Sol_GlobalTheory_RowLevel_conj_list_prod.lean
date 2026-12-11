-- Prove2me | solution 1 for GlobalTheory.RowLevel.conj_list_prod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:33:18.547487+00:00
-- url     : https://prove2.me/submissions/5a2c3ed7-eae9-404d-ad58-bcef0a721b19

import Mathlib
theorem solution {G ι : Type} [Group G] (b : G) (h : ι → G) (l : List ι) :
    b⁻¹ * (l.map h).prod * b = (l.map fun i => b⁻¹ * h i * b).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← ih]; group
