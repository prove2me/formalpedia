-- Prove2me | solution 1 for Formalism.L2.DIV.NumDatum.sum_nuPad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:33:39.783154+00:00
-- url     : https://prove2.me/submissions/18b5e2e0-7f84-42ce-a3e1-0bfad04f14f8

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
open Formalism.L2.DIV.NumDatum
variable (N : NumDatum)
namespace Formalism.L2.DIV.NumDatum
theorem _root_.solution (δ : Code N) {j : ℕ} (hj : j ≤ N.R.m + 1) (z : RPl N.R) :
    ∑ i, N.nuPad δ j z i = ((N.nuAbs δ j z : ℚ) : ℝ) := by
  have hle : N.R.N (j - 1) ≤ N.Nm := N.N_le_Nm (j - 1) (by omega)
  unfold nuPad nuAbs
  refine (sum_pad (fun i => ((N.nu δ j z i : ℚ) : ℝ)) hle).trans ?_
  rw [Rat.cast_sum]
end Formalism.L2.DIV.NumDatum
