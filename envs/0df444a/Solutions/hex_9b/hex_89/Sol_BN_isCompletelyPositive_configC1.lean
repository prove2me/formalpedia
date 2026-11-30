-- Prove2me | solution 1 for BN.isCompletelyPositive_configC1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:19:10.663774+00:00
-- url     : https://prove2.me/submissions/e0e1493e-4ac1-4158-ac0a-7ba3b315118f

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_21.hex_20.Thm_BN_configQ_pos
import Theorems.hex_8b.hex_61.Thm_BN_isCompletelyPositive_mul_conj_diagonal
import Theorems.hex_83.hex_d8.Thm_BN_kernel_gram_isCompletelyPositive


set_option autoImplicit true
open Matrix
open scoped Matrix
open BN
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type*} [CommRing R]
set_option linter.unusedSectionVars false
noncomputable section
open Finset
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)
namespace BN
theorem _root_.solution (hs : ∀ i, 0 < s i) (ht : ∀ i, 0 < t i)
    (hmono : Monotone t) (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j)
    (hγ : 0 < configγ s t ρ x) :
    IsCompletelyPositive (configC1 s t ρ x) := by
  have hG :=
    kernel_gram_isCompletelyPositive t (configQ s t ρ x) (configγ s t ρ x)
      (fun i => configQ_pos s t hρ x (hs i)) hγ hmono ht x hx
  have hρnn : ∀ j, 0 ≤ ρ j := fun j => (hρ j).le
  unfold configC1
  exact isCompletelyPositive_mul_conj_diagonal hG hρnn
end BN
