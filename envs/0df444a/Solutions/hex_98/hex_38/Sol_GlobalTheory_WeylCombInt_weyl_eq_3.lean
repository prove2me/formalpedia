-- Prove2me | solution 3 for GlobalTheory.WeylCombInt.weyl_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:35:52.211454+00:00
-- url     : https://prove2.me/submissions/e435d821-20d4-4e89-bf5d-ef1a950e67fe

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
  | (try unfold Formalism.GradedWeylDivisibility.weyl; try unfold le_rfl; try unfold WeylLatticeDuality.weyl; first | rfl | omega | ring | norm_num | simp_all | grind)
