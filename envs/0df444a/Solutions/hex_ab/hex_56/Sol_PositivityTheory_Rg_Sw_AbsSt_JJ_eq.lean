-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.AbsSt.JJ_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T03:10:24.874649+00:00
-- url     : https://prove2.me/submissions/fa2f2008-b673-4de7-9f3f-05992519a029

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_e4.hex_a5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_GramDiagUnitary
import Definitions.hex_e3.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CayleyMulConjTranspose
import Definitions.hex_c5.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_CayleyInverseConjTransposeMulApply
import Theorems.hex_20.hex_f1.Thm_PositivityTheory_Rg_Sw_KAKB_cayley_mul_inverse
import Theorems.hex_cc.hex_d1.Thm_PositivityTheory_Rg_Sw_KAKB_complex_structure_cayley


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
theorem _root_.solution : JJ n = C0 n * (Complex.I • S0 n) * C1 n := by
  rw [← complex_structure_cayley, Matrix.mul_assoc, cayley_mul_inverse, Matrix.mul_one]
end PositivityTheory.Rg.Sw.AbsSt
