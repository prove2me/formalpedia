-- Prove2me | solution 1 for GlobalTheory.UnipKill.herm_neg_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T07:27:18.070696+00:00
-- url     : https://prove2.me/submissions/2ebc3c42-b4c1-4c55-8260-01bc761c147b

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipKill
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N : ℕ}
variable (G : Matrix (Fin N) (Fin N) E)
theorem solution (x y : Fin N → E) : herm G x (-y) = - herm G x y := by
  unfold herm cc
  simp [Finset.sum_neg_distrib, neg_mul, mul_neg]
