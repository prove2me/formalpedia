-- Prove2me | solution 1 for GKSLClosureThermalRicci.qubit_gad_isospectral_rational_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:03:02.251669+00:00
-- url     : https://prove2.me/submissions/363b6144-6a8d-4a9d-9c98-8b075362dc57

import Definitions.hex_d0.hex_80.Def_GKSLClosureThermalRicci_88AVC0

open GKSLClosureThermalRicci

theorem solution (p q kn kd : Int) :
    let s := p + q
    4 * s * s * kn * kn - 4 * (2 * s * s + p * q) * kn * kd + 3 * (s * s + 2 * p * q) * kd * kd
    = (2 * kn - 3 * kd) * (2 * s * s * kn - (s * s + 2 * p * q) * kd) := by
  grind
