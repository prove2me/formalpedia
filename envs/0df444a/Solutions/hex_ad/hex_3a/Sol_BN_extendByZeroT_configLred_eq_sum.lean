-- Prove2me | solution 1 for BN.extendByZeroT_configLred_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:42:41.926139+00:00
-- url     : https://prove2.me/submissions/1bfbbe51-426f-434e-b675-6f7eb2cdcf86

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_26.hex_46.Thm_BN_configLred_eq_weightedLaplacian
import Theorems.hex_96.hex_48.Thm_BN_extendByZeroT_smul
import Theorems.hex_e4.hex_6a.Thm_BN_extendByZeroT_sum
import Theorems.hex_4e.hex_ab.Thm_BN_extendByZeroT_vecMulVec_sub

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
theorem _root_.solution (hs : ∀ i, 0 < s i) (hρ : ∀ j, 0 < ρ j)
    (hγ : 0 < configγ s t ρ x) :
    extendByZeroT (k := k) (configLred s t ρ x hs hρ hγ) =
      ∑ j, ∑ ℓ,
        (if j < ℓ then -(configLred s t ρ x hs hρ hγ j ℓ) else 0) •
          vecMulVec (e (idxY (k := k) j) - e (idxY ℓ))
            (e (idxY (k := k) j) - e (idxY ℓ)) := by
  nth_rw 1 [configLred_eq_weightedLaplacian s t ρ x hs hρ hγ]
  simp_rw [extendByZeroT_sum, extendByZeroT_smul, extendByZeroT_vecMulVec_sub]
end BN
