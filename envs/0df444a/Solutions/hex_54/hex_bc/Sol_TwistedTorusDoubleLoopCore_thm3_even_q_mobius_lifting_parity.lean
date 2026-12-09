-- Prove2me | solution 1 for TwistedTorusDoubleLoopCore.thm3_even_q_mobius_lifting_parity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:38:25.320309+00:00
-- url     : https://prove2.me/submissions/3f963724-722f-43b4-b252-04faa8088c9c

import Definitions.hex_57.hex_29.Def_TwistedTorusDoubleLoopCore_84ERQW
import Theorems.hex_8c.hex_a8.Thm_TwistedTorusDoubleLoopCore_pellLucas_odd

open TwistedTorusDoubleLoopCore

theorem solution (p r : Nat) :
    (2 * (r * r) + 2 * r - 1 + 2 * r * (p - 1) : Int) % 2 = 1 ∧
    pellLucas r % 2 = 1 := by
  refine ⟨?_, pellLucas_odd r⟩
  have h1 : (2 * r * (p - 1) : Int) = 2 * (r * (p - 1)) := Int.mul_assoc _ _ _
  omega
