-- Prove2me | solution 1 for Formalism.L2.DIV.lpF_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:02:47.68303+00:00
-- url     : https://prove2.me/submissions/c3be4b6a-8c5f-45e3-a1b5-72075e0e3dd4

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
import Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
import Theorems.hex_87.hex_e6.Thm_Formalism_L2_DIV_lpFeasible_le
import Theorems.hex_bc.hex_bb.Thm_Formalism_L2_DIV_zero_mem_lpFeasible
import Theorems.hex_b3.hex_35.Thm_Formalism_L2_DIV_gamma_sub
import Theorems.hex_be.hex_bf.Thm_Formalism_L2_DIV_flat_mem_lpFeasible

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
theorem _root_.solution (hl : 2 ≤ l) (hd : 2 ≤ d) (hD : ∀ s, 0 ≤ Ds s) (hflat : ∀ a b, Ds a ≤ (l : ℝ) * Ds b) :
    lpF l d Ds = (∑ s, Ds s) / ((l : ℝ) ^ 2 - 1) := by
  have hS : sSup (lpFeasible l d Ds) = (∑ s, Ds s) / ((l : ℝ) + 1) :=
    le_antisymm (csSup_le ⟨0, zero_mem_lpFeasible l d Ds hD⟩ (lpFeasible_le l d Ds hl))
      (le_csSup ⟨_, lpFeasible_le l d Ds hl⟩ (flat_mem_lpFeasible l d Ds hl hd hD hflat))
  unfold lpF
  rw [hS, gamma_sub l hl]
end Formalism.L2.DIV
