-- Prove2me | solution 1 for P2M_GlobalTheory_PolForm_pairingDual__Multi_two_b73f96dd9c2d
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T13:17:11.36078+00:00
-- url     : https://prove2.me/submissions/24748597-dd4f-4b4b-91b2-ca1e32c44abf

import Mathlib
set_option autoImplicit false
theorem solution {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : Fin 2 → Module.Dual K V) (u v : V) :
    exteriorPower.pairingDual K V 2 (exteriorPower.ιMulti K 2 f) (exteriorPower.ιMulti K 2 ![u, v]) =
      f 0 u * f 1 v - f 0 v * f 1 u := by
  rw [exteriorPower.pairingDual_ιMulti_ιMulti]
  simp [Matrix.det_fin_two]
  ring
