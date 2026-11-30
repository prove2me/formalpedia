-- Prove2me | solution 1 for BN.N_eq_det_fromThreeCols
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:20:40.574335+00:00
-- url     : https://prove2.me/submissions/7d1a63de-8a08-48a9-9cd6-fcb1747659f4

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Definitions.hex_dc.hex_be.Def_BN_TN_Convex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Theorems.hex_82.hex_10.Thm_BN_updateCol_two_eq_fromThreeCols
import Theorems.hex_f1.hex_26.Thm_P2M_BN___isUnit_a95a6e36eb65


set_option autoImplicit true
open BN
open Function Matrix Set
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
namespace BN
theorem _root_.solution (hq : ∀ i, 0 < q i) (x : ℝ) :
    N t q x =
      (fromThreeCols (𝒜 t q *ᵥ Pi.single 0 1) (𝒜 t q *ᵥ Pi.single 1 1)
        (bhat t q x)).det := by
  have hA : IsUnit (𝒜 t q).det := (isUnit_iff_isUnit_det _).mp (𝒜_isUnit t q hq)
  have hcramer := det_smul_inv_mulVec_eq_cramer (𝒜 t q) (bhat t q x) hA
  unfold N Δ
  have hsmul :
      (𝒜 t q).det * ((𝒜 t q)⁻¹ *ᵥ bhat t q x) 2 =
        ((𝒜 t q).det • (𝒜 t q)⁻¹ *ᵥ bhat t q x) 2 := by
    rw [Pi.smul_apply, smul_eq_mul]
  rw [hsmul, hcramer, cramer_apply, updateCol_two_eq_fromThreeCols]
end BN
