-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_orbit1_block_spectrum_and_dims
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:29:56.72705+00:00
-- url     : https://prove2.me/submissions/18a3ecf6-7df0-49d3-ac4a-1a8a0999e0ac

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution (q C x : Int) :
    let A := q * C + 1
    let B := q * A + 1
    let qe := (q - 1) * A + 1
    let a1 := q * (A + B - 1) - 1
    let k := q * A * B
    -- M_B^(1) = [[q*(C-1) - 1, q^e], [q*C, q^e - q - 1]] has eigenvalues {q*(A-1)-1, -(q+1)}
    (x - (q * (C - 1) - 1)) * (x - (qe - q - 1)) - qe * (q * C) =
      (x - (q * (A - 1) - 1)) * (x + (q + 1)) ∧
    -- M_const^(1) = [[q*(C+B-1)-1, q^e], [q*C, q*B - q - 1 + q^e]] has eigenvalues {a1, q^2*A - 1}
    (x - (q * (C + B - 1) - 1)) * (x - (q * B - q - 1 + qe)) - qe * (q * C) =
      (x - a1) * (x - (q * q * A - 1)) ∧
    -- Exact multiplicity sum of all 5 rational Orbit-1 eigenspaces equals k
    (1 + C + (q * B - 1) + (q - 1) * C * B + C * ((q * q - q + 1) * B - 1)) = k := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> grind
