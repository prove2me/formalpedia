-- Prove2me | solution 1 for BN.gram_inv_castSucc_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:12:30.325564+00:00
-- url     : https://prove2.me/submissions/4ba244b6-cab7-41d2-9889-32e8fb30d833

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_c5.hex_eb.Def_BN_TN_Truncated
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Theorems.hex_16.hex_50.Thm_BN_schurComplementEntry_diag_pos_of_posDef
import Theorems.hex_8f.hex_05.Thm_BN_isUnit_det_of_isUnit
import Theorems.hex_2b.hex_a2.Thm_BN_dotProduct_nonsing_inv_comm
import Theorems.hex_c5.hex_52.Thm_BN_mulVec_sum_castSucc
import Theorems.hex_d9.hex_2c.Thm_BN_mulVec_sum_last
import Theorems.hex_0c.hex_d0.Thm_BN_dotProduct_sum_castSucc
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_ab.hex_8c.Thm_BN_IsTotallyNonneg_apply
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero



set_option autoImplicit true
open Matrix Function
open BN
variable {ι : Type*} {r : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
variable {k p : ℕ}
open Finset
namespace BN
theorem _root_.solution {m : ℕ}
    (Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hZ : Z.PosDef)
    (Pα Pβ : Fin (m + 1) → ℝ) :
    Pα ⬝ᵥ (Z⁻¹ *ᵥ Pβ) =
      (fun i : Fin m => Pα i.castSucc) ⬝ᵥ
          ((Z.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
            fun i : Fin m => Pβ i.castSucc) +
        (1 / schurComplementEntry Z Fin.castSucc (Fin.last m) (Fin.last m)) *
          (Pα (Fin.last m) -
            (fun i : Fin m => Pα i.castSucc) ⬝ᵥ
              ((Z.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
                fun i : Fin m => Z i.castSucc (Fin.last m))) *
          (Pβ (Fin.last m) -
            (fun i : Fin m => Pβ i.castSucc) ⬝ᵥ
              ((Z.submatrix Fin.castSucc Fin.castSucc)⁻¹ *ᵥ
                fun i : Fin m => Z i.castSucc (Fin.last m))) := by
  set A := Z.submatrix Fin.castSucc Fin.castSucc
  set b : Fin m → ℝ := fun i => Z i.castSucc (Fin.last m)
  set d := schurComplementEntry Z Fin.castSucc (Fin.last m) (Fin.last m)
  set resP := fun P : Fin (m + 1) → ℝ =>
    P (Fin.last m) - (fun i : Fin m => P i.castSucc) ⬝ᵥ (A⁻¹ *ᵥ b)
  have hA : A.PosDef := hZ.submatrix (Fin.castSucc_injective (n := m))
  have hlast : Fin.last m ∉ Set.range Fin.castSucc := by
    rintro ⟨i, hi⟩
    exact (Fin.castSucc_lt_last i).ne hi
  have hdpos :=
    schurComplementEntry_diag_pos_of_posDef hZ Fin.castSucc
      (Fin.castSucc_injective (n := m)) hlast
  have hd0 : d ≠ 0 := hdpos.ne'
  have hZsym : Z.IsSymm := isHermitian_iff_isSymm.mp hZ.1
  have hrow : (fun i : Fin m => Z (Fin.last m) i.castSucc) = b :=
    funext fun i => (hZsym.apply _ _)
  have hdetZ : IsUnit Z.det := isUnit_det_of_isUnit hZ.isUnit
  have hdetA : IsUnit A.det := isUnit_det_of_isUnit hA.isUnit
  have hZx : Z *ᵥ (Z⁻¹ *ᵥ Pβ) = Pβ := by
    rw [mulVec_mulVec, mul_nonsing_inv Z hdetZ, one_mulVec]
  set x := Z⁻¹ *ᵥ Pβ
  have hxcast : A *ᵥ (fun j => x j.castSucc) =
      fun i => Pβ i.castSucc - x (Fin.last m) * b i := by
    ext i
    have := congrArg (fun v => v i.castSucc) hZx
    have hx := mulVec_sum_castSucc Z x i
    simp only [b, x] at hx this
    linarith
  have hxlead : (fun j => x j.castSucc) =
      A⁻¹ *ᵥ fun i => Pβ i.castSucc - x (Fin.last m) * b i := by
    have := congrArg (fun w => A⁻¹ *ᵥ w) hxcast
    rw [mulVec_mulVec, nonsing_inv_mul A hdetA, one_mulVec] at this
    exact this
  have hxlast_eq :
      b ⬝ᵥ (fun j => x j.castSucc) + Z (Fin.last m) (Fin.last m) * x (Fin.last m) =
        Pβ (Fin.last m) := by
    have := congrArg (fun v => v (Fin.last m)) hZx
    rw [mulVec_sum_last, hrow] at this
    exact this
  have hbAu :
      b ⬝ᵥ (A⁻¹ *ᵥ fun i => Pβ i.castSucc) =
        (fun i : Fin m => Pβ i.castSucc) ⬝ᵥ (A⁻¹ *ᵥ b) :=
    dotProduct_nonsing_inv_comm hA.1 hA.isUnit _ _
  have hxlast : x (Fin.last m) = resP Pβ / d := by
    have hlast' := hxlast_eq
    rw [hxlead] at hlast'
    have hlin :
        b ⬝ᵥ (A⁻¹ *ᵥ fun i => Pβ i.castSucc - x (Fin.last m) * b i) =
          b ⬝ᵥ (A⁻¹ *ᵥ fun i => Pβ i.castSucc) -
            x (Fin.last m) * (b ⬝ᵥ (A⁻¹ *ᵥ b)) := by
      have hfun :
          (fun i => Pβ i.castSucc - x (Fin.last m) * b i) =
            (fun i => Pβ i.castSucc) - x (Fin.last m) • b := by
        funext i
        simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hfun, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    rw [hlin, hbAu] at hlast'
    have hddef : d =
        Z (Fin.last m) (Fin.last m) - b ⬝ᵥ (A⁻¹ *ᵥ b) := by
      simp [d, schurComplementEntry, A, b, hrow, submatrix_apply]
    have hmuld : x (Fin.last m) * d = resP Pβ := by
      simp only [resP]
      linear_combination hlast' + x (Fin.last m) * hddef
    exact (eq_div_iff hd0).2 hmuld
  have hLHS : Pα ⬝ᵥ x =
      (fun i : Fin m => Pα i.castSucc) ⬝ᵥ (fun j => x j.castSucc) +
        Pα (Fin.last m) * x (Fin.last m) :=
    dotProduct_sum_castSucc Pα x
  rw [hLHS, hxlead]
  have hlinα :
      (fun i : Fin m => Pα i.castSucc) ⬝ᵥ
          (A⁻¹ *ᵥ fun i => Pβ i.castSucc - x (Fin.last m) * b i) =
        (fun i : Fin m => Pα i.castSucc) ⬝ᵥ (A⁻¹ *ᵥ fun i => Pβ i.castSucc) -
          x (Fin.last m) *
            ((fun i : Fin m => Pα i.castSucc) ⬝ᵥ (A⁻¹ *ᵥ b)) := by
    have hfun :
        (fun i => Pβ i.castSucc - x (Fin.last m) * b i) =
          (fun i => Pβ i.castSucc) - x (Fin.last m) • b := by
      funext i
      simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun, mulVec_sub, mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hlinα, hxlast]
  unfold resP
  field_simp [hd0]
  ring
end BN
