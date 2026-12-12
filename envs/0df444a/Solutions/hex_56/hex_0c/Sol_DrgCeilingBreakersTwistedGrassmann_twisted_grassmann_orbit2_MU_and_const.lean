-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_orbit2_MU_and_const
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:29:33.249993+00:00
-- url     : https://prove2.me/submissions/1b196c4d-b5b2-411a-815f-1441e89b7b6e

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution (q A x : Int) :
    -- M_U = [[-1, q^2*A], [1, q*A - q - 1]] has exact integer eigenvalues {q*A - 1, -(q + 1)}
    (x - (-1)) * (x - (q * A - q - 1)) - q * q * A = (x - (q * A - 1)) * (x + (q + 1)) ∧
    -- M_const (3x3) trace = a1 + (q*(A-1) - 1) + (-1) where a1 = q^2*A + q*A - 1
    ((A - 1) + ((q - 1) * A - 1) + (q * q * A + q * A - q - 1)) =
      (q * q * A + q * A - 1) + (q * (A - 1) - 1) + (-1) ∧
    -- Exact dimension sum of all 6 orthogonal subspaces equals k = q*A*(q*A + 1)
    (3 + 2 * (A - 1) + 2 * (A - 1) + (q - 1) * A + (q * A - 1) * (A - 1) +
      q * (q - 1) * A * A + (q - 2) * A) = q * A * (q * A + 1) := by
  try simp only [bsmDiffNum, bsmExcNum, parabolaMarginNum, twistedGaloisPoly]
  repeat' apply And.intro
  all_goals first | (norm_num; done) | ring
