-- Prove2me | solution 1 for BN.elimGramE_embed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:13:47.429452+00:00
-- url     : https://prove2.me/submissions/7e9e599b-910c-413c-a289-9d5df4930f01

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
import Theorems.hex_2e.hex_d6.Thm_BN_elimEE_isSymm
import Theorems.hex_f3.hex_c9.Thm_BN_elimEE_posDef
import Theorems.hex_95.hex_77.Thm_BN_mul_inv_of_isUnit_real
import Theorems.hex_58.hex_07.Thm_BN_elimColE_embed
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
theorem _root_.solution (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
    (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j)
    (hx : ∀ j, 0 ≤ x j) (a b : Option (Fin k)) :
    elimGramE s t ρ x (elimEEmbed a) (elimEEmbed b) = elimEE s t ρ x a b := by
  have hU : IsUnit (elimEE s t ρ x) := (elimEE_posDef s t ρ x hs ht hρ hx).isUnit
  have hmul := mul_inv_of_isUnit_real hU
  have hsym := elimEE_isSymm s t ρ x
  simp only [elimGramE, elimColE_embed]
  have hcol : (fun i => elimEE s t ρ x b i) = fun i => elimEE s t ρ x i b :=
    funext fun i => hsym.apply i b
  rw [hcol]
  have hdot :
      (fun i => elimEE s t ρ x a i) ⬝ᵥ
          ((elimEE s t ρ x)⁻¹ *ᵥ fun i => elimEE s t ρ x i b) =
        (elimEE s t ρ x *ᵥ
          ((elimEE s t ρ x)⁻¹ *ᵥ fun i => elimEE s t ρ x i b)) a := by
    simp [mulVec, dotProduct]
  rw [hdot, mulVec_mulVec, hmul, one_mulVec]
end BN
