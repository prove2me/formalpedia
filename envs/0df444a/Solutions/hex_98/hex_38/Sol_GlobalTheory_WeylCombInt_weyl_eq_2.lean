-- Prove2me | solution 2 for GlobalTheory.WeylCombInt.weyl_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:49:48.955485+00:00
-- url     : https://prove2.me/submissions/0d12ffe2-d1af-40d2-ab77-0429497bd3ac

import Mathlib
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
import Definitions.hex_59.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombMemIff
import Theorems.hex_da.hex_17.Thm_GlobalTheory_StdDual_weyl_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylCombInt
open Formalism.L2.DIV
theorem solution (N : ℕ) (ν : Fin N → ℕ) :
    Formalism.GradedWeylDivisibility.weyl ℤ N N le_rfl ν = WeylLatticeDuality.weyl ℤ N N le_rfl ν := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
