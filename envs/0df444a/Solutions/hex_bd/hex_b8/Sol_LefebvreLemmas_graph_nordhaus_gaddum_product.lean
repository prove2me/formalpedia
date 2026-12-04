-- Prove2me | solution 1 for LefebvreLemmas.graph_nordhaus_gaddum_product
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T07:50:36.762478+00:00
-- url     : https://prove2.me/submissions/dee14a7f-2fd9-42e2-99cf-4d8845d47515

import Mathlib

set_option autoImplicit false
theorem solution {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k l : ℕ} (C : G.Coloring (Fin k)) (D : Gᶜ.Coloring (Fin l)) :
    Fintype.card V ≤ k * l := by
  classical
  let f : V → Fin k × Fin l := fun v => (C v, D v)
  have hi : Function.Injective f := by
    intro u v h
    by_contra huv
    by_cases ha : G.Adj u v
    · exact C.valid ha (congrArg Prod.fst h)
    · exact D.valid (show Gᶜ.Adj u v from ⟨huv, ha⟩) (congrArg Prod.snd h)
  simpa using Fintype.card_le_of_injective f hi
