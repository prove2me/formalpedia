-- Prove2me | solution 1 for MitoUscDressedThermoCert.ground_state_quadrature_squeezing_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T02:36:37.693316+00:00
-- url     : https://prove2.me/submissions/881eacd8-3cbd-4da6-ae5a-0708a172ec5e

theorem solution (w0 nu_m : Int) (hlt : nu_m < w0) :
    (w0 * w0 + nu_m * nu_m) - 2 * (w0 * nu_m) = (w0 - nu_m) * (w0 - nu_m) /\
    2 * (w0 * nu_m) < w0 * w0 + nu_m * nu_m /\
    (2 * 87 * 71 = 12354 /\ 87 * 87 + 71 * 71 = 12610 /\ 2 * 6177 = 12354 /\ 2 * 6305 = 12610) := by
  have hId : (w0 * w0 + nu_m * nu_m) - 2 * (w0 * nu_m) = (w0 - nu_m) * (w0 - nu_m) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm nu_m w0]
    omega
  have hPos : 0 < (w0 - nu_m) * (w0 - nu_m) := Int.mul_pos (by omega) (by omega)
  exact ⟨hId, by omega, ⟨rfl, rfl, rfl, rfl⟩⟩
