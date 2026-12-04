-- Prove2me | solution 1 for Formalism.L2.DIV.sum_zmod_sub_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:51:57.210154+00:00
-- url     : https://prove2.me/submissions/6f338bd4-89fd-4ba7-9c1c-9e74f9c58db9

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
theorem _root_.solution (x : ZMod d → ℝ) (c : ZMod d) : ∑ s, x (s - c) = ∑ s, x s :=
  Fintype.sum_equiv (Equiv.subRight c) _ _ (fun _ => rfl)
end Formalism.L2.DIV
