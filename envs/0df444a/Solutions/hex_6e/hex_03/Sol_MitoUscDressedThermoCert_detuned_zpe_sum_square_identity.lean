-- Prove2me | solution 1 for MitoUscDressedThermoCert.detuned_zpe_sum_square_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:35:07.467004+00:00
-- url     : https://prove2.me/submissions/eb645cfd-ac82-4f54-81d0-d301064c466b

theorem solution (nu_p nu_m wc w0 g : Int)
    (hTr : nu_p * nu_p + nu_m * nu_m = wc * wc + w0 * w0 + 4 * (g * g))
    (hProd : nu_p * nu_m = wc * w0) :
    (nu_p + nu_m) * (nu_p + nu_m) = (wc + w0) * (wc + w0) + 4 * (g * g) := by
  have hL : (nu_p + nu_m) * (nu_p + nu_m) = nu_p * nu_p + nu_m * nu_m + 2 * (nu_p * nu_m) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm nu_m nu_p]
    omega
  have hR : (wc + w0) * (wc + w0) = wc * wc + w0 * w0 + 2 * (wc * w0) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm w0 wc]
    omega
  rw [hL, hR, hTr, hProd]
  omega
