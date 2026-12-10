-- Prove2me | solution 1 for MitoUscDressedThermoCert.n_dipole_pzw_dark_manifold_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:38:25.615122+00:00
-- url     : https://prove2.me/submissions/d93c7e8b-3c5f-472c-b43c-7d04b54d3056

theorem solution (N : Nat) (hN : 2 <= N) :
    1 + (N - 1) = N /\ N <= 2 * (N - 1) := by
  exact ⟨by omega, by omega⟩
