-- Prove2me | solution 3 for DeletionCode.FiniteWalkRules.selectedRules_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:49:03.70877+00:00
-- url     : https://prove2.me/submissions/505ceb1c-3688-473e-a256-de57f346e040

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold selectedRules; first | rfl | simp_all | ring | omega | grind | aesop)
