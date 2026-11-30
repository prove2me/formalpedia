-- Prove2me | solution 1 for PI.HookSteps.Cap.capelli_left_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:43:45.994+00:00
-- url     : https://prove2.me/submissions/df46e415-8b1b-4ac0-a6d0-e106cc02902f

import Definitions.hex_4b.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliMain
import Definitions.hex_c0.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliOps
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
noncomputable section
open PI PI.HookSteps PI.HookSteps.Cap
open MvPolynomial Finset
namespace PI.HookSteps.Cap
theorem _root_.solution : CapLeft := by
  intro N
  unfold Formalism.CohomologicalDescent.HeightDescentMinors.capelli Lw
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 2
  congr 1
  funext j
  have hE : polE N (σ j) j = Eop (xo N) (dop N) (σ j) (id j) := rfl
  simp only [Formalism.CohomologicalDescent.HeightDescentMinors.capA, hE, id]
  congr 2
  simp [map_sub, map_natCast]
end PI.HookSteps.Cap
