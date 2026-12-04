-- Prove2me | solution 1 for Formalism.L2.Col.fockL_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:11:40.351074+00:00
-- url     : https://prove2.me/submissions/7bb7152e-c5be-4d70-ae75-630c9c9f94ce

import Mathlib
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Definitions.hex_f5.hex_e4.Def_Formalism_LocalToGlobal_Columns_FockNormSubstitutionBound
import Theorems.hex_78.hex_50.Thm_Formalism_L2_DIV_fockL_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {σ : Type}
namespace Formalism.L2.Col
theorem _root_.solution (f : MvPolynomial σ ℂ) : fockL f f = (fockN f : ℂ) := by
  rw [fockL_apply]
  unfold fockS fockN
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast
  rfl
end Formalism.L2.Col
