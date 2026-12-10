-- Prove2me | solution 1 for MitoUscDressedThermoCert.coulomb_dipole_pzw_spectral_invariance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:37:17.812675+00:00
-- url     : https://prove2.me/submissions/3f595099-d292-433d-bbb6-6dd3b077c7a2

theorem solution (w0 g : Int) :
    (w0 * w0 + 4 * (g * g)) + w0 * w0 = w0 * w0 + (w0 * w0 + 4 * (g * g)) /\
    (w0 * w0 + 4 * (g * g)) * (w0 * w0) - 4 * (g * g) * (w0 * w0) = (w0 * w0) * (w0 * w0) := by
  have h1 : (w0 * w0 + 4 * (g * g)) * (w0 * w0) - 4 * (g * g) * (w0 * w0) = (w0 * w0) * (w0 * w0) := by
    rw [Int.add_mul]
    omega
  exact ⟨by omega, h1⟩
