-- Prove2me | solution 1 for MitoUscDressedThermoCert.coulomb_vs_dipole_matter_weight_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:37:57.450501+00:00
-- url     : https://prove2.me/submissions/461b71d9-7b58-48f7-b264-9332bad36efd

theorem solution (w0 nu_m : Int) (hpos : 0 < nu_m) (hlt : nu_m < w0) :
    nu_m * nu_m < w0 * w0 /\
    2 * (nu_m * nu_m) < w0 * w0 + nu_m * nu_m /\
    w0 * w0 + nu_m * nu_m < 2 * (w0 * w0) /\
    w0 * w0 + nu_m * nu_m = nu_m * nu_m + w0 * w0 := by
  have hsq : nu_m * nu_m < w0 * w0 := by
    have h1 : nu_m * nu_m < nu_m * w0 := Int.mul_lt_mul_of_pos_left hlt hpos
    have h2 : nu_m * w0 < w0 * w0 := Int.mul_lt_mul_of_pos_right hlt (by omega)
    omega
  exact ⟨hsq, by omega, by omega, by omega⟩
