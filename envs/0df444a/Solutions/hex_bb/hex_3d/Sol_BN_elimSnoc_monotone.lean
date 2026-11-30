-- Prove2me | solution 1 for BN.elimSnoc_monotone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:03:10.008911+00:00
-- url     : https://prove2.me/submissions/7705fb1f-6117-4b34-9035-a0ccb3d4ad84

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
theorem _root_.solution {m : ℕ} {e : Fin m → Fin k} (he : Monotone e)
    {z : Fin k} (hz : ∀ i, e i ≤ z) : Monotone (elimSnoc e z) := by
  intro a b hab
  by_cases hb : b = Fin.last m
  · subst hb
    by_cases ha : a = Fin.last m
    · subst ha
      simp [elimSnoc]
    · simp [elimSnoc, ha]
      exact hz _
  · have ha : a ≠ Fin.last m := by
      intro ha
      exact hb (le_antisymm (Fin.le_last b) (ha ▸ hab))
    simp [elimSnoc, ha, hb]
    refine he ?_
    rw [← Fin.castSucc_le_castSucc_iff, Fin.castSucc_castPred, Fin.castSucc_castPred]
    exact hab
end BN
