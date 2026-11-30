-- Prove2me | solution 1 for BN.M_eq_elimC0_add_C1_add_Lred
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:04:50.83913+00:00
-- url     : https://prove2.me/submissions/0e6fd62f-e3ba-4355-bcb6-adce77eb039a

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_d6.hex_74.Thm_BN_extendByZeroT_add
import Theorems.hex_19.hex_96.Thm_BN_elimSchurR_eq_C1_add_Lred
import Theorems.hex_b2.hex_e0.Thm_BN_M_eq_elimC0_add_extend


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
    (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) (hγ : 0 < configγ s t ρ x) :
    M (Xconfig s t ρ x) =
      elimC0 s t ρ x +
        extendByZeroT (k := k) (configC1 s t ρ x) +
          extendByZeroT (k := k) (configLred s t ρ x hs hρ hγ) := by
  rw [M_eq_elimC0_add_extend s t ρ x hs ht hρ hx,
    elimSchurR_eq_C1_add_Lred s t ρ x hs ht hρ hx hγ, extendByZeroT_add]
  ac_rfl
end BN
