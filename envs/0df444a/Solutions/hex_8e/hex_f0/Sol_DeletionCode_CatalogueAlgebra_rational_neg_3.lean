-- Prove2me | solution 3 for DeletionCode.CatalogueAlgebra.rational_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:42:51.756989+00:00
-- url     : https://prove2.me/submissions/29d6279a-90ae-427c-a7ff-164e207147aa

import Definitions.hex_50.hex_5c.Def_DeletionCode_RelationSavings
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Definitions.hex_f1.hex_77.Def_DeletionCode_CatalogueAlgebra
set_option autoImplicit true
open DeletionCode DeletionCode.CatalogueAlgebra
open HeaderRecovery SignedSupport SignedRuleCount RuleSetGraph ConnectedBlocks CatalogueBridge
open scoped BigOperators
theorem solution {L : ℕ} (u : Gram L → ℤ) : rational (-u) = -rational u := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold rational; first | rfl | omega | ring | norm_num | simp_all | grind)
