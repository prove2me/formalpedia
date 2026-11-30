-- Prove2me | solution 1 for P2M_BN___11_651df7ec79ef
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:34:47.284059+00:00
-- url     : https://prove2.me/submissions/faf2ee23-07ad-44d6-b8b9-327175d7da85

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_c1.hex_c9.Thm_P2M_BN___apply_a711fad19abf
attribute [local simp] BN.v_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution : 𝒜 t q 1 1 = 1 + 2 * m t q 2 := by
  rw [𝒜_apply]
  simp only [↓reduceIte, v_one, m]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine congrArg (1 + ·) ?_
  calc
    ∑ r, q r * (-Real.sqrt 2 * t r) * (-Real.sqrt 2 * t r)
        = ∑ r, 2 * (q r * t r ^ 2) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          calc
            q r * (-Real.sqrt 2 * t r) * (-Real.sqrt 2 * t r)
                = q r * (Real.sqrt 2 * t r) * (Real.sqrt 2 * t r) := by ring
              _ = q r * (Real.sqrt 2 * Real.sqrt 2 * (t r * t r)) := by ring
              _ = q r * (2 * t r ^ 2) := by simp [hsq, sq]
              _ = 2 * (q r * t r ^ 2) := by ring
    _ = 2 * ∑ r, q r * t r ^ 2 := (Finset.mul_sum _ _ _).symm
end BN
