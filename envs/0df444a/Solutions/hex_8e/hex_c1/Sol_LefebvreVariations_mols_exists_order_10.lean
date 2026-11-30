-- Prove2me | solution 1 for LefebvreVariations.mols_exists_order_10
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T15:14:47.411869+00:00
-- url     : https://prove2.me/submissions/670bff36-814d-45f0-b3a6-1324a6498ce3

import Mathlib

def L1 : Fin 10 → Fin 10 → Fin 10 := ![![6, 2, 0, 3, 9, 7, 1, 5, 8, 4], ![3, 4, 5, 0, 1, 8, 6, 2, 7, 9], ![4, 3, 6, 1, 5, 2, 7, 9, 0, 8], ![8, 1, 2, 5, 0, 3, 9, 6, 4, 7], ![1, 5, 3, 2, 8, 4, 0, 7, 9, 6], ![2, 8, 7, 6, 3, 9, 4, 0, 1, 5], ![9, 0, 8, 4, 7, 1, 5, 3, 6, 2], ![7, 9, 1, 8, 6, 5, 2, 4, 3, 0], ![5, 6, 9, 7, 4, 0, 3, 8, 2, 1], ![0, 7, 4, 9, 2, 6, 8, 1, 5, 3]]
def L2 : Fin 10 → Fin 10 → Fin 10 := ![![0, 7, 1, 9, 2, 3, 8, 4, 5, 6], ![6, 8, 5, 7, 9, 4, 3, 0, 2, 1], ![1, 5, 4, 0, 6, 8, 7, 3, 9, 2], ![7, 6, 2, 3, 8, 1, 4, 9, 0, 5], ![4, 2, 8, 5, 3, 9, 0, 1, 6, 7], ![3, 0, 9, 2, 4, 7, 5, 6, 1, 8], ![5, 3, 6, 4, 0, 2, 1, 7, 8, 9], ![8, 9, 7, 1, 5, 0, 6, 2, 3, 4], ![9, 1, 0, 6, 7, 5, 2, 8, 4, 3], ![2, 4, 3, 8, 1, 6, 9, 5, 7, 0]]

theorem solution :
    ∃ f : Fin 10 × Fin 10 → Fin 10 × Fin 10,
      Function.Injective f ∧
      (∀ r, Function.Injective fun c => (f (r, c)).1) ∧
      (∀ r, Function.Injective fun c => (f (r, c)).2) ∧
      (∀ c, Function.Injective fun r => (f (r, c)).1) ∧
      (∀ c, Function.Injective fun r => (f (r, c)).2) :=
  ⟨fun p => (L1 p.1 p.2, L2 p.1 p.2), by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
