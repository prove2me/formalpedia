-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HopfLe.PrismComb.stepMap_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T14:29:53.581383+00:00
-- url     : https://prove2.me/submissions/41de738d-2124-4e6f-9925-782ce96cca9e

import Mathlib
import Definitions.hex_08.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BisimplicialActionSecondFactor
import Definitions.hex_f0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct GlobalTheory.CatCoh MainStatements.Hodge GlobalTheory.CompanionTheory.HodgeCx GlobalTheory.CompanionTheory.HopfLe
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfLe GlobalTheory.CompanionTheory.HopfLe.PrismComb
theorem solution (q : ℕ) : stepMap q 0 = cst (q + 1) 1 := by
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
  | (try unfold stepMap; try unfold cst; first | rfl | simp_all | ring | omega | grind | aesop)
