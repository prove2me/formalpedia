-- Prove2me | solution 1 for BN.elimGramZLead_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:19:13.835324+00:00
-- url     : https://prove2.me/submissions/356e2646-f4c1-4189-8069-74ede15f7932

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
import Theorems.hex_84.hex_f6.Thm_BN_gram_inv_castSucc_step
import Theorems.hex_30.hex_a0.Thm_BN_elimZLead_posDef
import Theorems.hex_2c.hex_5d.Thm_BN_elimZLead_castSucc
import Theorems.hex_a5.hex_3a.Thm_BN_elimColZLead_castSucc
import Theorems.hex_c6.hex_c4.Thm_BN_elimRes_succ
import Theorems.hex_99.hex_b4.Thm_BN_elimPivot_succ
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
    {m : ℕ} (hm : m + 1 ≤ k) :
    elimGramZLead s t ρ x hm =
      elimGramZLead s t ρ x (Nat.le_of_succ_le hm) +
        (1 / elimPivot s t ρ x ⟨m, Nat.lt_of_succ_le hm⟩) •
          vecMulVec (elimRes s t ρ x ⟨m, Nat.lt_of_succ_le hm⟩)
            (elimRes s t ρ x ⟨m, Nat.lt_of_succ_le hm⟩) := by
  ext α β
  have hZ := elimZLead_posDef s t ρ x hs ht hρ hm
  have hstep :=
    gram_inv_castSucc_step (elimZLead s t ρ x hm) hZ
      (elimColZLead s t ρ x hm α) (elimColZLead s t ρ x hm β)
  have hA := elimZLead_castSucc s t ρ x hm
  have hPα := elimColZLead_castSucc s t ρ x hm α
  have hPβ := elimColZLead_castSucc s t ρ x hm β
  have hresα := elimRes_succ s t ρ x hm α
  have hresβ := elimRes_succ s t ρ x hm β
  have hpiv := elimPivot_succ s t ρ x hm
  simp only [elimGramZLead, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply]
  rw [hstep, hA, hPα, hPβ, hpiv, hresα, hresβ]
  ring
end BN
