-- Prove2me | solution 1 for P2M_GlobalTheory_PolForm__Multi_two_swap_39870c6fa949
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:15:12.452069+00:00
-- url     : https://prove2.me/submissions/6d287e47-f751-401e-8c8b-7cd6a4d0e497

import Mathlib
set_option autoImplicit false
theorem solution {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] (u v : V) :
    exteriorPower.ιMulti K 2 ![u, v] = -exteriorPower.ιMulti K 2 ![v, u] := by
  have h := (exteriorPower.ιMulti K 2).map_swap ![u, v] (i := 0) (j := 1) (by decide)
  have e : (![u, v] ∘ ⇑(Equiv.swap (0 : Fin 2) 1)) = ![v, u] := by
    ext i; fin_cases i <;> simp
  rw [e] at h
  rw [h]; simp
