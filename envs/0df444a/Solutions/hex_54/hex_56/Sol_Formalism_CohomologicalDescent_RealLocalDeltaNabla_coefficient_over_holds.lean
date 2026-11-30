-- Prove2me | solution 1 for Formalism.CohomologicalDescent.RealLocalDeltaNabla.coefficient_over_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T23:13:12.914858+00:00
-- url     : https://prove2.me/submissions/4a1d7956-e81f-4d02-b12a-659c6fc813da

import Definitions.hex_18.hex_af.Def_Formalism_PieriBlockIdeals_LocalFaithfullyFlat
import Definitions.hex_4e.hex_01.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_SL2BinomialLattices
import Definitions.hex_0f.hex_51.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ExactExponentLatticeIncl
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_46.hex_19.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealLocalDeltaNabla
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
open MvPolynomial TensorProduct
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.RealLocalDeltaNabla
open Formalism.GradedWeylDivisibility Formalism.UG Formalism.RankGapBounds.JumpSetsAlt Formalism.RankGapBounds.FormsTensorLocalization Formalism.CohomologicalDescent.LA Formalism.CohomologicalDescent.SL2BinomialLattices
namespace Formalism.CohomologicalDescent.RealLocalDeltaNabla
theorem _root_.solution : CoeffOver := by
  intro O₀ O _ _ _ _ _ hinj l hl
  refine ⟨charZero_of_injective_algebraMap hinj, fun h => hl ?_⟩
  have h' : IsUnit (algebraMap O₀ O (l : O₀)) := by simpa using h
  exact IsUnit.of_map (algebraMap O₀ O) _ h'
end Formalism.CohomologicalDescent.RealLocalDeltaNabla
