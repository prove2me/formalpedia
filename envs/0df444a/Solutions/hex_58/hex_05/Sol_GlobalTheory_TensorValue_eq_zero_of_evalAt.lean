-- Prove2me | solution 1 for GlobalTheory.TensorValue.eq_zero_of_evalAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:30:53.697946+00:00
-- url     : https://prove2.me/submissions/ae7d740a-972f-4d21-b106-3eec3780d83c

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_ef.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorValueOfTriangularLaw
import Theorems.hex_b3.hex_5e.Thm_GlobalTheory_TensorValue_evalAt_detPol
import Theorems.hex_68.hex_d0.Thm_GlobalTheory_TensorValue_eval_eq_evalAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.TensorValue
open Formalism.L2.LamCM
namespace GlobalTheory.TensorValue
theorem _root_.solution {n : ℕ} {K : Type} [Field K] [Infinite K] (p : Pol n K)
    (h : ∀ w : Matrix (Fin n) (Fin n) K, w.det ≠ 0 → DualWeyl.evalAt w p = 0) : p = 0 := by
  have hd : detPol n K ≠ 0 := fun h0 => by
    have h1 := evalAt_detPol (K := K) (1 : Matrix (Fin n) (Fin n) K)
    rw [h0, map_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have h1 : p * detPol n K = 0 := MvPolynomial.funext fun v => by
    rw [map_zero, eval_eq_evalAt, map_mul, evalAt_detPol]
    by_cases hw : (Matrix.of fun a s => v (a, s)).det = 0
    · rw [hw, mul_zero]
    · rw [h _ hw, zero_mul]
  exact (mul_eq_zero.mp h1).resolve_right hd
end GlobalTheory.TensorValue
