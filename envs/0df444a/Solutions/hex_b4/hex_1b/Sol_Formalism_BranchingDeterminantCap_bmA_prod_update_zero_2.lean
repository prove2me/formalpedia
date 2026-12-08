-- Prove2me | solution 2 for Formalism.BranchingDeterminantCap.bmA_prod_update_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:30:58.617299+00:00
-- url     : https://prove2.me/submissions/97789a0e-6e48-411f-8f8c-30141c97f411

import Mathlib
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fc.hex_64.Def_Formalism_BranchSandwichDivisors_StatementW
import Definitions.hex_fe.hex_77.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MemBranchRangeOfDefectEq
import Definitions.hex_9f.hex_91.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_BranchMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility
noncomputable section
open Formalism Formalism.BranchingDeterminantCap
variable {A : Type*} [Ring A]
theorem solution {n : ℕ} (g : Fin (n + 1) → A) (w : A) :
    (List.ofFn (Function.update g 0 w)).prod = w * (List.ofFn fun i : Fin n => g i.succ).prod := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | exact map_inv₀ _ _ | simp
