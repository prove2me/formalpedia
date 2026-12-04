-- Prove2me | solution 1 for Formalism.L2.DIV.gamma_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:01:45.648488+00:00
-- url     : https://prove2.me/submissions/d0a89848-9d55-49f0-b4d9-c9d9fa4833d4

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
variable (l d : ℕ) [NeZero d] (Ds : ZMod d → ℝ)
namespace Formalism.L2.DIV
theorem _root_.solution (hl : 2 ≤ l) (S : ℝ) :
    (l : ℝ) / ((l : ℝ) ^ 2 - 1) * S - S / ((l : ℝ) + 1) = S / ((l : ℝ) ^ 2 - 1) := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h1 : (l : ℝ) + 1 ≠ 0 := by linarith
  have h2 : (l : ℝ) - 1 ≠ 0 := by linarith
  have h3 : (l : ℝ) ^ 2 - 1 = ((l : ℝ) - 1) * ((l : ℝ) + 1) := by ring
  rw [h3]
  field_simp
  ring
end Formalism.L2.DIV
