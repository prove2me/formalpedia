-- Prove2me | solution 2 for DrgBannaiItoQuantumRicci.hermitian_forms_all_dr_parabola
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:27:58.029505+00:00
-- url     : https://prove2.me/submissions/3efd202f-7f19-43a6-8ee5-cb8763255d3c

import Theorems.hex_2d.hex_1e.Thm_DrgBannaiItoQuantumRicci_mul_ge_mul_of_ge

open DrgBannaiItoQuantumRicci

theorem solution (r R v : Int) (hr : r ≥ 2) (hR : R ≥ 16) (hv : v ≥ 16) :
    let c2 := r * (r - 1)
    let a1 := r - 2
    -- Cleared by (r + 1): (2*c2 - 4)*(R - 1) + (4*c2 - a1^2)*(r + 1) = (r + 1)*(2*(r - 2)*R + 3*r^2 - 2*r)
    (2 * c2 - 4) * (R - 1) + (4 * c2 - a1 * a1) * (r + 1)
      = (r + 1) * (2 * (r - 2) * R + 3 * r * r - 2 * r) ∧
    (2 * (r - 2) * R + 3 * r * r - 2 * r) * v > 4 * c2 := by
  dsimp only
  have hr2 : r * r ≥ 4 := mul_ge_mul_of_ge hr hr (by omega) (by omega)
  have hterm1 : 2 * (r - 2) * R ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  have h3r2 : 3 * (r * r) - 2 * r ≥ 2 * (r * r - r) := by
    have : r * r ≥ 4 := hr2
    omega
  have hcore : 2 * (r - 2) * R + 3 * r * r - 2 * r ≥ 2 * (r * (r - 1)) := by
    have heq : 3 * r * r - 2 * r - 2 * (r * (r - 1)) = r * r := by grind
    omega
  have hc2pos : r * (r - 1) ≥ 2 := mul_ge_mul_of_ge hr (by omega : r - 1 ≥ 1) (by omega) (by omega)
  have hv2 : (2 * (r - 2) * R + 3 * r * r - 2 * r) * v ≥ (2 * (r * (r - 1))) * 16 :=
    mul_ge_mul_of_ge hcore hv (by omega) (by omega)
  refine ⟨by grind, ?_⟩
  omega
