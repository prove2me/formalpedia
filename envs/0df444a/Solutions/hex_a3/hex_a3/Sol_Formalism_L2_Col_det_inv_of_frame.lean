-- Prove2me | solution 1 for Formalism.L2.Col.det_inv_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:53:56.796949+00:00
-- url     : https://prove2.me/submissions/d8d740c6-7d2f-4dc4-8bab-6d71c7ec8b0b

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Theorems.hex_a0.hex_2d.Thm_Formalism_L2_Col_inv_eq_of_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.Forms Matrix MvPolynomial Formalism.L2.DIV
open Formalism.REAL (fockF)
open Formalism.GradedWeylDivisibility (blockAct)
open scoped ComplexOrder Pointwise
variable {E K : Type} [Field E] [Field K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (G o : Matrix (Fin n) (Fin n) ℂ) (h : oᴴ * G * o = 1) :
    (G⁻¹).det = ((‖o.det‖ ^ 2 : ℝ) : ℂ) := by
  rw [inv_eq_of_frame G o h, Matrix.det_mul, Matrix.det_conjTranspose]
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
end Formalism.L2.Col
