-- Prove2me | solution 2 for DeletionCode.FiniteWalkRules.selectedRules_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:47:07.528853+00:00
-- url     : https://prove2.me/submissions/381cf6ea-edaa-4ba6-9bf9-a7ac0ef35adf

import Definitions.hex_2a.hex_10.Def_DeletionCode_WalkSelection
import Definitions.hex_56.hex_ca.Def_DeletionCode_FiniteGenerating
import Definitions.hex_f1.hex_77.Def_DeletionCode_CatalogueAlgebra
import Definitions.hex_f1.hex_20.Def_DeletionCode_FiniteWalkRules
set_option autoImplicit true
open DeletionCode DeletionCode.FiniteWalkRules
open HeaderRecovery SignedSupport SignedRuleCount
open CatalogueAlgebra WalkSelection FiniteGenerating
variable {k m : ℕ}
theorem solution
    (p : Fin (m + 1) → Gram (windowLength k) → ℤ) :
    selectedRules p ∅ = ∅ := by 
  first | rfl | exact bot_le | exact le_top | exact le_rfl | (ext; simp) | simp | ring | omega
