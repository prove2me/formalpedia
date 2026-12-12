-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.latin_square_quotient_saturation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:27:43.435393+00:00
-- url     : https://prove2.me/submissions/ea5e6a0f-53fa-4a08-a70e-b70e45f44022

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S
import Theorems.hex_05.hex_13.Thm_DrgCeilingBreakersTwistedGrassmann_mul_nonneg_of_nonneg

open DrgCeilingBreakersTwistedGrassmann

theorem solution (g n : Int) (hg : g ≥ 2) (hn : n ≥ g + 1) :
    let k := g * (n - 1)
    let lam := (n - 2) + (g - 1) * (g - 2)
    let mu := g * (g - 1)
    bsmExcNum k lam mu (n - g) = 2 * g * (g - 1) * (g - 2) * (n + 1) ∧
    bsmExcNum k lam mu (n - g) ≥ 0 := by
  dsimp only [bsmExcNum]
  have hid :
      4 * (n - g) * (n - g - (n - 2 + (g - 1) * (g - 2))) +
        2 * (g * (n - 1)) * (g * (g - 1) - 2) =
      2 * g * (g - 1) * (g - 2) * (n + 1) := by
    grind
  refine ⟨hid, ?_⟩
  rw [hid]
  exact mul_nonneg_of_nonneg
    (mul_nonneg_of_nonneg (mul_nonneg_of_nonneg (by omega) (by omega)) (by omega)) (by omega)
