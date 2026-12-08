-- Prove2me | solution 1 for GlobalTheory.GoodMetric.RootDiscrPerm.det_vandermonde_comp_perm
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:45:27.834476+00:00
-- url     : https://prove2.me/submissions/70b8cfb4-b060-495e-8e7a-cc32c5201811

import Mathlib.LinearAlgebra.Vandermonde

set_option autoImplicit false

theorem solution {R : Type*} [CommRing R] {N : ℕ}
    (v : Fin N → R) (σ : Equiv.Perm (Fin N)) :
    (Matrix.vandermonde (fun i => v (σ i))).det =
      ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * (Matrix.vandermonde v).det := by
  exact Matrix.det_permute σ (Matrix.vandermonde v)
