-- Prove2me | solution 1 for BsdL0ModularityGaloisThm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T16:39:50.235278+00:00
-- url     : https://prove2.me/submissions/2bb09e71-f072-405d-94f7-f213c266027c

import Mathlib

theorem solution {V L : Type*} [AddCommGroup V] [AddCommGroup L]
    (galois_map : V →+ L) (local_condition_closed : AddSubgroup L)
    (modularity_lifted : Prop)
    (hlift : modularity_lifted)
    (hloc : ∀ v : V, galois_map v ∈ local_condition_closed) :
    modularity_lifted ∧ ∀ v : V, galois_map v ∈ local_condition_closed :=
  ⟨hlift, hloc⟩
