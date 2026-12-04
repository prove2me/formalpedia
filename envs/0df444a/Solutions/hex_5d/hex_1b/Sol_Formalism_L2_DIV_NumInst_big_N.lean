-- Prove2me | solution 1 for Formalism.L2.DIV.NumInst.big_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:33:13.918154+00:00
-- url     : https://prove2.me/submissions/742d6f53-0f5e-470d-9eee-94665158e5ba

import Mathlib
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_1f.hex_55.Def_Formalism_LocalToGlobal_Divisibility_NumbersLink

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
open Formalism.BasicNotions
open Formalism.LatticeIndexTer (ph)
open Formalism.L2.DIV.NumInst
open Formalism.BasicNotions.Examples₂
namespace Formalism.L2.DIV.NumInst
theorem _root_.solution (j : ℕ) (hj : j ≤ 2) : (numBig.R.N j : ℚ) ≤ 40 := by
  have : numBig.R.N j ≤ 40 := by
    show numBig.R.k + j * (numBig.R.t + 1) ≤ 40
    rw [big_k, large_parameter_sqrt_bound]
    omega
  exact_mod_cast this
end Formalism.L2.DIV.NumInst
