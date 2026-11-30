-- Prove2me | solution 1 for BN.MX_snoc_y_eq_gram_add_diag
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:36:05.846323+00:00
-- url     : https://prove2.me/submissions/835fb532-12e2-42ca-ab92-e58d6799cf84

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
import Theorems.hex_59.hex_a4.Thm_BN_elimSnoc_last
import Theorems.hex_fa.hex_d1.Thm_BN_elimIDiag_last
import Theorems.hex_f7.hex_0b.Thm_BN_MX_y_z
import Theorems.hex_a3.hex_21.Thm_BN_elimRowY_last
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix
import Theorems.hex_1b.hex_7d.Thm_BN_MX_z_z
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
    {m : ℕ} (e : Fin m → Fin k) (he : e.Injective) {jidx : Fin k} {ℓ : Fin p}
    (hj : jidx ∉ Set.range e) :
    (M (Xconfig s t ρ x)).submatrix (elimRowY e ℓ) (idxZ (p := p) ∘ elimSnoc e jidx) =
      elimGramZY s t (ρ ℓ) (x ℓ) e jidx +
        diagonal (elimIDiag s (configD t ρ x) e) := by
  ext a b
  simp only [submatrix_apply, Function.comp_apply, Matrix.add_apply, diagonal_apply,
    elimGramZY, of_apply]
  by_cases ha : a = Fin.last m
  · subst ha
    simp only [elimRowY_last, elimIDiag_last]
    rw [MX_y_z s t ρ x hs hρ]
    simp
  · have hae : elimRowY e ℓ a = idxZ (p := p) (e (a.castPred ha)) := by
      simp [elimRowY, ha]
    have hrow : elimSnoc e jidx a = e (a.castPred ha) := by
      simp [elimSnoc, ha]
    rw [hae, MX_z_z s t ρ x hs ht hρ]
    have hab_iff : e (a.castPred ha) = elimSnoc e jidx b ↔ a = b := by
      by_cases hb : b = Fin.last m
      · subst hb
        simp [elimSnoc_last]
        constructor
        · intro h
          exact (hj ⟨a.castPred ha, h⟩).elim
        · intro h
          exact (ha h).elim
      · have hbe : elimSnoc e jidx b = e (b.castPred hb) := by simp [elimSnoc, hb]
        rw [hbe]
        constructor
        · intro h
          have : a.castPred ha = b.castPred hb := he h
          rw [← Fin.castSucc_castPred a ha, ← Fin.castSucc_castPred b hb, this]
        · intro hab
          subst hab
          rfl
    simp [ha, hrow, hab_iff, elimIDiag]
end BN
