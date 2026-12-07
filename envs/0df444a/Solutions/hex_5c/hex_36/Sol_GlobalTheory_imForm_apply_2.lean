-- Prove2me | solution 2 for GlobalTheory.imForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:56.063752+00:00
-- url     : https://prove2.me/submissions/0d2956cf-974d-436a-b3e6-24c85235f068

import Mathlib
import Definitions.hex_72.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeTwoMulOfForallScale
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtGramOfImFormConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open scoped ContDiff
noncomputable section
open GlobalTheory
theorem solution {g : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (v w : Fin g → ℂ) :
    imForm H v w = (HermFrame.form H v w).im := by 
  rfl
