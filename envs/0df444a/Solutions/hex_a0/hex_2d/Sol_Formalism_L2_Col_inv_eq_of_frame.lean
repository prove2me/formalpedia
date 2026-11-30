-- Prove2me | solution 1 for Formalism.L2.Col.inv_eq_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:44:42.041969+00:00
-- url     : https://prove2.me/submissions/6af78182-40a8-47f2-825c-43c4be60d039

import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_2d.hex_1c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LDlatLemmas
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas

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
theorem _root_.solution (G o : Matrix (Fin n) (Fin n) ℂ) (h : oᴴ * G * o = 1) : G⁻¹ = o * oᴴ := by
  have hu : IsUnit o.det := Matrix.isUnit_det_of_left_inverse h
  have h1 : o * (oᴴ * G) = 1 := by
    rw [← Matrix.inv_eq_left_inv h]
    exact Matrix.mul_nonsing_inv o hu
  have h2 : o * oᴴ * G = 1 := by rw [Matrix.mul_assoc]; exact h1
  have hu2 : IsUnit (o * oᴴ).det := Matrix.isUnit_det_of_right_inverse h2
  rw [← Matrix.inv_eq_right_inv h2, Matrix.nonsing_inv_nonsing_inv _ hu2]
end Formalism.L2.Col
