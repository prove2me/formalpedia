-- Prove2me | solution 2 for DeletionCode.CatalogueAlgebra.rational_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:14:58.677703+00:00
-- url     : https://prove2.me/submissions/7bdac111-0227-45d2-80b8-79b6c93efb74

import Definitions.hex_50.hex_5c.Def_DeletionCode_RelationSavings
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Definitions.hex_f1.hex_77.Def_DeletionCode_CatalogueAlgebra
set_option autoImplicit true
open DeletionCode DeletionCode.CatalogueAlgebra
open HeaderRecovery SignedSupport SignedRuleCount RuleSetGraph ConnectedBlocks CatalogueBridge
open scoped BigOperators
theorem solution {L : ℕ} (u : Gram L → ℤ) : rational (-u) = -rational u := by 
  first | rfl | exact map_neg _ _
