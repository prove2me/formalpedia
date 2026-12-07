-- Prove2me | solution 2 for DeletionCode.CatalogueAlgebra.rational_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:36.492187+00:00
-- url     : https://prove2.me/submissions/9f070d63-df15-4f06-8533-798bc59c5fc8

import Definitions.hex_50.hex_5c.Def_DeletionCode_RelationSavings
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Definitions.hex_f1.hex_77.Def_DeletionCode_CatalogueAlgebra
set_option autoImplicit true
open DeletionCode DeletionCode.CatalogueAlgebra
open HeaderRecovery SignedSupport SignedRuleCount RuleSetGraph ConnectedBlocks CatalogueBridge
open scoped BigOperators
theorem solution {L : ℕ} : rational (0 : Gram L → ℤ) = 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
