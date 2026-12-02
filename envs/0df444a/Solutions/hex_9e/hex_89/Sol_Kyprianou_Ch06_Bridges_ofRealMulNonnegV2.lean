-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ofRealMulNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:18:53.657825+00:00
-- url     : https://prove2.me/submissions/d5381309-9fe4-4f57-a176-9335279ededa

import Mathlib
theorem solution (p q : Real) (hp : 0 ≤ p) : ENNReal.ofReal (p * q) = ENNReal.ofReal p * ENNReal.ofReal q := ENNReal.ofReal_mul hp
