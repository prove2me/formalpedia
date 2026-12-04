-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.k_sub_one_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:01:31.282856+00:00
-- url     : https://prove2.me/submissions/738e32b8-3798-4efb-abfa-06ea13c747d8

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
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)
namespace Formalism.L2.DIV.NumDatum
theorem _root_.solution : 0 ≤ (N.R.k : ℝ) - 1 := by
  have h := N.R.m_add_three_le_k
  have h1 : (1 : ℝ) ≤ (N.R.k : ℝ) := by exact_mod_cast (by omega : 1 ≤ N.R.k)
  linarith
end Formalism.L2.DIV.NumDatum
