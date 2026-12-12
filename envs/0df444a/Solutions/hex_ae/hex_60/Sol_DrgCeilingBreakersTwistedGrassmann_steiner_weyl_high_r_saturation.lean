-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.steiner_weyl_high_r_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:28:50.069273+00:00
-- url     : https://prove2.me/submissions/348b4193-ddd8-4e77-b66f-6e7186c3192b

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
import Theorems.hex_00.hex_ac.Thm_DrgCeilingBreakersTwistedGrassmann_mul_pos_of_pos_pos

open DrgCeilingBreakersTwistedGrassmann

theorem solution (K r : Int) (hK : K ≥ 2) (hr_lo : r ≥ K + 1)
    (hr : r ≥ K * K - 2 * K + 1) :
    let k := K * (r - 1)
    let lam := (r - 2) + (K - 1) * (K - 1)
    let mu := K * K
    let x_hi := K * K - 2 * K
    2 * x_hi ≤ lam ∧
    bsmExcNum k lam mu x_hi = 2 * K * (r - 1) * (K * K - 2 * K + 2) ∧
    bsmExcNum k lam mu x_hi > 0 := by
  dsimp only [bsmExcNum]
  have hksq : (K - 1) * (K - 1) = K * K - 2 * K + 1 := by grind
  have h2x : 2 * (K * K - 2 * K) ≤ (r - 2) + (K - 1) * (K - 1) := by omega
  have hid :
      4 * (K * K - 2 * K) * ((K * K - 2 * K) - ((r - 2) + (K - 1) * (K - 1))) +
        2 * (K * (r - 1)) * (K * K - 2) =
      2 * K * (r - 1) * (K * K - 2 * K + 2) := by
    grind
  have hsqpos : (K - 1) * (K - 1) ≥ 1 := mul_pos_of_pos_pos (by omega) (by omega)
  have hr1 : r - 1 > 0 := by omega
  have hq : K * K - 2 * K + 2 > 0 := by omega
  exact ⟨h2x, hid, by rw [hid]; exact mul_pos_of_pos_pos (mul_pos_of_pos_pos (by omega) hr1) hq⟩
