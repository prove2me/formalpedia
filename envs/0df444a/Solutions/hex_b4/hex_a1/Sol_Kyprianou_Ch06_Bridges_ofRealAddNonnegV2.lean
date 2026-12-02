-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ofRealAddNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:19:14.284156+00:00
-- url     : https://prove2.me/submissions/b47af3d0-647b-4195-b38a-e61bb117450b

import Mathlib
theorem solution (p q : Real) (hp : 0 ≤ p) (hq : 0 ≤ q) : ENNReal.ofReal (p + q) = ENNReal.ofReal p + ENNReal.ofReal q := ENNReal.ofReal_add hp hq
