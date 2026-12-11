-- Prove2me | solution 1 for GlobalTheory.PolForm.wedge_two_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T05:33:19.32522+00:00
-- url     : https://prove2.me/submissions/18ee57ad-ed63-49e4-bb29-2af13870ab27

import Mathlib
theorem solution {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (z : ⋀[K]^2 V)
    (h : ∀ f : Fin 2 → Module.Dual K V,
      exteriorPower.pairingDual K V 2 (exteriorPower.ιMulti K 2 f) z = 0) : z = 0 := by
  let b := Module.finBasis K V
  apply (b.exteriorPower 2).ext_elem
  intro s
  rw [exteriorPower.basis_repr_apply]
  unfold exteriorPower.ιMultiDual
  simp only [exteriorPower.ιMulti_family]
  simpa using h _
