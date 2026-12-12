-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_root_bracket_and_vertex_ordering_all_qe
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:30:24.906006+00:00
-- url     : https://prove2.me/submissions/b224584e-d95e-4882-a8ca-e1eb45e5c765

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
import Theorems.hex_05.hex_13.Thm_DrgCeilingBreakersTwistedGrassmann_mul_nonneg_of_nonneg
import Theorems.hex_00.hex_ac.Thm_DrgCeilingBreakersTwistedGrassmann_mul_pos_of_pos_pos

open DrgCeilingBreakersTwistedGrassmann

theorem solution (q A : Int) (hq : q ≥ 2) (hA : A ≥ 3) :
    let a1 := q * q * A + q * A - 1
    let x_big := q * q * A - 1
    let x_mid := q * A - 1
    let x0_num := 2 * q * q * A - q - 2 -- represents 2 * x_0 where x_0 = q^2*A - (q+2)/2
    -- 1. Vertex a1/2 < x_0 < x_+(q,e) < x_big (cleared by factor 2):
    a1 < x0_num ∧
    x0_num < 2 * x_big ∧
    -- 2. Distance from vertex: (x_big - a1/2) < (a1/2 - x_mid), so x_+(q,e) is strictly closer
    --    to the parabola vertex than x_mid = q*A - 1 (and hence all smaller rational eigenvalues)!
    (2 * x_big - a1) < (a1 - 2 * x_mid) ∧
    -- 3. Sign change of P_{q,e} at x_0 = (2*q^2*A - q - 2)/2 and x_big = q^2*A - 1 (cleared by 4):
    4 * twistedGaloisPoly q A x_big > 0 ∧
    (x0_num * x0_num - 2 * (q * q * A - q - 2) * x0_num - 4 * (q * q * q * A - q - 1)) < 0 := by
  dsimp only [twistedGaloisPoly]
  have h1 : q * q * A + q * A - 1 < 2 * q * q * A - q - 2 := by
    have h2qA : 2 * q * q * A = 2 * (q * q * A) := by grind
    have hqA_ge : q * q * A - q * A ≥ 2 * q + 2 := by
      have hA3 : (q - 1) * A ≥ 3 * (q - 1) := by
        have : (q - 1) * (A - 3) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
        have : (q - 1) * (A - 3) = (q - 1) * A - 3 * (q - 1) := by grind
        omega
      have hq3 : q * ((q - 1) * A - 3) ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
      have hq3_eq : q * ((q - 1) * A - 3) = q * q * A - q * A - 3 * q := by grind
      omega
    omega
  have h2 : 2 * q * q * A - q - 2 < 2 * (q * q * A - 1) := by
    have : 2 * q * q * A = 2 * (q * q * A) := by grind
    omega
  have h3 : 2 * (q * q * A - 1) - (q * q * A + q * A - 1) < (q * q * A + q * A - 1) - 2 * (q * A - 1) := by
    omega
  have h4 : 4 * ((q * q * A - 1) * (q * q * A - 1) - (q * q * A - q - 2) * (q * q * A - 1) - (q * q * q * A - q - 1)) > 0 := by
    have hid :
        (q * q * A - 1) * (q * q * A - 1) - (q * q * A - q - 2) * (q * q * A - 1) - (q * q * q * A - q - 1) =
        q * q * A := by grind
    rw [hid]
    exact mul_pos_of_pos_pos (by omega) (mul_pos_of_pos_pos (mul_pos_of_pos_pos (by omega) (by omega)) (by omega))
  have h5 :
      (2 * q * q * A - q - 2) * (2 * q * q * A - q - 2) -
      2 * (q * q * A - q - 2) * (2 * q * q * A - q - 2) -
      4 * (q * q * q * A - q - 1) < 0 := by
    have hid :
        (2 * q * q * A - q - 2) * (2 * q * q * A - q - 2) -
        2 * (q * q * A - q - 2) * (2 * q * q * A - q - 2) -
        4 * (q * q * q * A - q - 1) =
        -(q * q * (2 * ((q - 2) * A) + 1)) := by grind
    rw [hid]
    have hp1 : q * q > 0 := mul_pos_of_pos_pos (by omega) (by omega)
    have hp2 : 2 * ((q - 2) * A) + 1 > 0 := by
      have : (q - 2) * A ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
      omega
    have hp := mul_pos_of_pos_pos hp1 hp2
    omega
  exact ⟨h1, h2, h3, h4, h5⟩
