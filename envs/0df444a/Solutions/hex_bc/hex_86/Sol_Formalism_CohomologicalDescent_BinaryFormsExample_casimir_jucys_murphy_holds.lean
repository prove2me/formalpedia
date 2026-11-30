-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.casimir_jucys_murphy_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:27:13.277707+00:00
-- url     : https://prove2.me/submissions/619d8c8f-c135-452c-90fe-951a92031e83

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_d2.hex_de.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_depthPart_eq_sum_positionGenerators
import Theorems.hex_b2.hex_d6.Thm_Formalism_CohomologicalDescent_Symmetrization_casimir_on_tensor_holds
import Theorems.hex_6d.hex_41.Thm_Formalism_CohomologicalDescent_Symmetrization_casimir_recursion_holds
import Theorems.hex_05.hex_2d.Thm_Formalism_CohomologicalDescent_Symmetrization_factorGenerator_commute_of_ne
import Theorems.hex_b5.hex_1a.Thm_Formalism_CohomologicalDescent_Symmetrization_jucysMurphy_eq_sum_position_products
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
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : CasimirJM := by
  intro k R P M _ _ _ _ _ _ EM n j
  have h := casimir_recursion_holds (Module.End k (Tens R P M n)) R (factorGenerator k EM n)
    (fun i j hij a b c d => factorGenerator_commute_of_ne k EM i j hij a b c d) (j.val + 1)
  unfold Cas
  simp only [depthPart_eq_sum_positionGenerators EM n (j.val + 1) j.2, depthPart_eq_sum_positionGenerators EM n j.val j.2.le]
  rw [h, ← jucysMurphy_eq_sum_position_products]
  congr 1
  simp only [factorGenerator, dif_pos j.2, Fin.eta]
  exact casimir_on_tensor_holds k R P M n j
end Formalism.CohomologicalDescent.BinaryFormsExample
