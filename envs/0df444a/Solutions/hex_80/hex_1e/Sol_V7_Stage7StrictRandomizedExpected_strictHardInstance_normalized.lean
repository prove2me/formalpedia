-- Prove2me | solution 1 for V7.Stage7StrictRandomizedExpected.strictHardInstance_normalized
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:07:50.194749+00:00
-- url     : https://prove2.me/submissions/e886df24-7e52-480c-bb67-5c18adeb3347

import Definitions.hex_e3.hex_ce.Def_V7_Proofs_Stage7StrictRandomizedExpected_Randomized
import Definitions.hex_c1.hex_f5.Def_V7_Proofs_Stage7StrictRandomizedExpected_Expected
import Theorems.hex_e8.hex_1b.Thm_V7_Stage6StrictDeterministic_strictHardInstance


set_option autoImplicit true
open MeasureTheory
open V7 V7.Stage7StrictRandomizedExpected
open Stage6StrictDeterministic
attribute [local instance] Classical.propDecidable
namespace V7.Stage7StrictRandomizedExpected
theorem _root_.solution {eps H : ℝ} {x0 : StrictPoint}
    (heps : 0 < eps) (hH : 0 < H) :
    StrictNormalizedInstance eps x0 ((2 * eps) / H) (2 * H)
      (hardOracle eps x0 H) (hardMinimizer x0 H) := by
  rcases strictHardInstance eps x0 H heps hH with
    ⟨_, _, _, hconv, hcoercive, hgradient, hmin, hLip, hL, hR, hnorm⟩
  exact ⟨hconv, hcoercive, hgradient, hmin, hLip, hL, hR, hnorm⟩
end V7.Stage7StrictRandomizedExpected
