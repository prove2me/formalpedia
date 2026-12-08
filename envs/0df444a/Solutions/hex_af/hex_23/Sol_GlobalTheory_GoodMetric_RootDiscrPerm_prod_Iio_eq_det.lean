-- Prove2me | solution 1 for GlobalTheory.GoodMetric.RootDiscrPerm.prod_Iio_eq_det
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:48:09.001118+00:00
-- url     : https://prove2.me/submissions/3a155f34-e954-4857-a3b1-d67ae755905d

import Mathlib.LinearAlgebra.Vandermonde

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators

theorem solution {R : Type*} [CommRing R] {N : ℕ} (v : Fin N → R) :
    (∏ j : Fin N, ∏ i ∈ Finset.Iio j, (v j - v i)) = (Matrix.vandermonde v).det := by
  rw [Matrix.det_vandermonde]
  apply Finset.prod_comm' (by simp)
