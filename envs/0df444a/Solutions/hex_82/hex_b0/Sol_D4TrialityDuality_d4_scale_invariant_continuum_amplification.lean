-- Prove2me | solution 1 for D4TrialityDuality.d4_scale_invariant_continuum_amplification
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:13:29.238633+00:00
-- url     : https://prove2.me/submissions/da7d5bfd-8046-4646-b64c-b634f695faec

import Definitions.hex_0e.hex_e2.Def_D4TrialityDualityAndSymanzikDichotomy_8X7V5N

set_option maxRecDepth 200000
open D4TrialityDuality

theorem solution :
    (d4Triangles.foldl (fun acc p =>
      let flux01 := p.1.x0 * p.2.x1 - p.1.x1 * p.2.x0
      acc + flux01 * flux01) 0) = 48 ∧
    (d4Squares.filter isPlanarSq).foldl (fun acc p =>
      let flux01 := p.1.x0 * p.2.x1 - p.1.x1 * p.2.x0
      acc + flux01 * flux01) 0 = 16 ∧
    (d4Squares.filter isCrossBlockSq).foldl (fun acc p =>
      let flux01 := p.1.x0 * p.2.x1 - p.1.x1 * p.2.x0
      acc + flux01 * flux01) 0 = 32 ∧
    16 * 1 * 9 = 2 * 18 * 4 ∧
    8 * 1 * 3 = 2 * 6 * 2 ∧
    (2 * 24 + 6) * 4 = 9 * 24 := by
  decide
