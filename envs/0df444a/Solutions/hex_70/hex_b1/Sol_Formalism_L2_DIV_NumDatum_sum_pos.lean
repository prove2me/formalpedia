-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.sum_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:49:15.062211+00:00
-- url     : https://prove2.me/submissions/3156ada2-c021-4e16-a4e3-c7550f6ba9eb

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
import Theorems.hex_8d.hex_24.Thm_Formalism_L2_DIV_NumDatum_pos_injective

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
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)
namespace Formalism.L2.DIV.NumDatum
theorem _root_.solution (p n : ℕ) (g : RPl N.R → ℝ) : ∑ z, g (N.pos p z n) = ∑ z, g z :=
  Fintype.sum_bijective (fun z : RPl N.R => N.pos p z n)
    (Finite.injective_iff_bijective.1 (N.pos_injective p n)) _ _ (fun _ => rfl)
end Formalism.L2.DIV.NumDatum
