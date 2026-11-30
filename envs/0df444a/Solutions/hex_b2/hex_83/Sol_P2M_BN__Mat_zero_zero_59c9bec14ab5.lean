-- Prove2me | solution 1 for P2M_BN__Mat_zero_zero_59c9bec14ab5
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:22:35.602129+00:00
-- url     : https://prove2.me/submissions/a5b25fbd-61f7-4ce7-936a-cb86a1cf95a8

import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic


set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
theorem _root_.solution (γ : ℝ) (hγ : 0 < γ) :
    𝒦Mat t q γ 0 0 = a0 t q * (γ + a0 t q) / γ  := by
  have h00 : 𝒜 t q 0 0 = a0 t q := by
    simp [𝒜, a0, m, v, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hV : Vvec t q 0 = a0 t q := by
    simp [Vvec, Matrix.mulVec_single, h00]
  simp only [𝒦Mat, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, hV, h00, smul_eq_mul]
  field_simp



