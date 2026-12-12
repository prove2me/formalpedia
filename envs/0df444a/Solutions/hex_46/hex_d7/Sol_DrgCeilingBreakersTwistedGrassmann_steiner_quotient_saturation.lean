-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.steiner_quotient_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:28:33.57239+00:00
-- url     : https://prove2.me/submissions/317dd77d-0c95-49b7-a91e-2c5c1f304e03

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
import Theorems.hex_05.hex_13.Thm_DrgCeilingBreakersTwistedGrassmann_mul_nonneg_of_nonneg
import Theorems.hex_00.hex_ac.Thm_DrgCeilingBreakersTwistedGrassmann_mul_pos_of_pos_pos

open DrgCeilingBreakersTwistedGrassmann

theorem solution (K r : Int) (hK : K ≥ 2) (hr : r ≥ K + 1) :
    let k := K * (r - 1)
    let lam := (r - 2) + (K - 1) * (K - 1)
    let mu := K * K
    bsmExcNum k lam mu (r - 1 - K) = 2 * K * K * ((K - 2) * r + K) ∧
    bsmExcNum k lam mu (r - 1 - K) > 0 := by
  dsimp only [bsmExcNum]
  have hid :
      4 * (r - 1 - K) * (r - 1 - K - ((r - 2) + (K - 1) * (K - 1))) +
        2 * (K * (r - 1)) * (K * K - 2) =
      2 * K * K * ((K - 2) * r + K) := by
    grind
  refine ⟨hid, ?_⟩
  rw [hid]
  have h1 : 2 * K * K > 0 := mul_pos_of_pos_pos (by omega) (by omega)
  have h2 : (K - 2) * r + K > 0 := by
    have : (K - 2) * r ≥ 0 := mul_nonneg_of_nonneg (by omega) (by omega)
    omega
  exact mul_pos_of_pos_pos h1 h2
