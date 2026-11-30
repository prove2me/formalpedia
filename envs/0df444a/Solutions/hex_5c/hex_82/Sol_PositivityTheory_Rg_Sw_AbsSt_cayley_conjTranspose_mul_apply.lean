-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.cayley_conjTranspose_mul_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:00.986324+00:00
-- url     : https://prove2.me/submissions/1c8f6748-b250-4990-97f3-5a41adf33150

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_e4.hex_a5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GramDiagUnitary
import Definitions.hex_e3.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CayleyMulConjTranspose
import Definitions.hex_c5.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CayleyInverseConjTransposeMulApply
import Theorems.hex_54.hex_e7.Thm_PositivityTheory_Rg_Sw_KAKB_cayley_conjTranspose_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Matrix
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.KAKA PositivityTheory.Rg.Sw.KAKB
variable {n : ℕ}
namespace PositivityTheory.Rg.Sw.AbsSt
theorem _root_.solution (X : M2 n) : (C0 n)ᴴ * (C0 n * X) = (2 : ℂ) • X := by
  rw [← Matrix.mul_assoc, cayley_conjTranspose_mul, Matrix.smul_mul, Matrix.one_mul]
end PositivityTheory.Rg.Sw.AbsSt
