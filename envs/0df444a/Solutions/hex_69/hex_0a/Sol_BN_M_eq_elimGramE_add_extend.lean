-- Prove2me | solution 1 for BN.M_eq_elimGramE_add_extend
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:25:14.222855+00:00
-- url     : https://prove2.me/submissions/2f8295ff-ab84-48b4-8a35-48c14bae13d4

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
import Theorems.hex_82.hex_1e.Thm_BN_MX_z_z0
import Theorems.hex_4b.hex_0b.Thm_BN_elim_configIdx_cases
import Theorems.hex_6a.hex_7d.Thm_BN_elimEEmbed_none
import Theorems.hex_53.hex_66.Thm_BN_elimEEmbed_some
import Theorems.hex_ff.hex_47.Thm_BN_elimEE_none_none
import Theorems.hex_14.hex_b8.Thm_BN_elimEE_none_some
import Theorems.hex_dd.hex_3d.Thm_BN_elimEE_some_none
import Theorems.hex_ca.hex_61.Thm_BN_elimEE_some_some
import Theorems.hex_54.hex_20.Thm_BN_extendByZeroT_y_y
import Theorems.hex_d9.hex_86.Thm_BN_extendByZeroT_z0_left
import Theorems.hex_a5.hex_97.Thm_BN_extendByZeroT_z_left
import Theorems.hex_93.hex_53.Thm_BN_extendByZeroT_z0_right
import Theorems.hex_ab.hex_02.Thm_BN_extendByZeroT_z_right
import Theorems.hex_9a.hex_9f.Thm_BN_elimGramE_embed
import Theorems.hex_e5.hex_b7.Thm_BN_elimGramE_embed_y
import Theorems.hex_16.hex_cf.Thm_BN_elimGramE_y_embed
import Theorems.hex_94.hex_f3.Thm_BN_elimGramE_y_y
import Theorems.hex_05.hex_de.Thm_BN_MX_z0_z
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
    (hx : ∀ j, 0 ≤ x j) :
    M (Xconfig s t ρ x) =
      elimGramE s t ρ x + extendByZeroT (k := k) (elimSchurR s t ρ x) := by
  ext α β
  refine elim_configIdx_cases
      (P := fun α =>
        M (Xconfig s t ρ x) α β =
          (elimGramE s t ρ x + extendByZeroT (k := k) (elimSchurR s t ρ x)) α β)
      α ?_ ?_ ?_
  · refine elim_configIdx_cases
        (P := fun β =>
          M (Xconfig s t ρ x) idxZ0 β =
            (elimGramE s t ρ x + extendByZeroT (k := k) (elimSchurR s t ρ x))
              idxZ0 β)
        β ?_ ?_ ?_
    · change M (Xconfig s t ρ x) idxZ0 idxZ0 =
          elimGramE s t ρ x idxZ0 idxZ0 +
            extendByZeroT (k := k) (elimSchurR s t ρ x) idxZ0 idxZ0
      rw [extendByZeroT_z0_left, add_zero]
      calc
        M (Xconfig s t ρ x) idxZ0 idxZ0
            = elimEE s t ρ x none none := (elimEE_none_none s t ρ x).symm
        _ = elimGramE s t ρ x (elimEEmbed none) (elimEEmbed none) :=
            (elimGramE_embed s t ρ x hs ht hρ hx none none).symm
        _ = elimGramE s t ρ x idxZ0 idxZ0 := by
            rw [elimEEmbed_none]
    · intro i
      change M (Xconfig s t ρ x) idxZ0 (idxZ i) =
          elimGramE s t ρ x idxZ0 (idxZ i) +
            extendByZeroT (k := k) (elimSchurR s t ρ x) idxZ0 (idxZ i)
      rw [extendByZeroT_z_right, add_zero]
      calc
        M (Xconfig s t ρ x) idxZ0 (idxZ i)
            = 0 := MX_z0_z s t ρ x i
        _ = elimEE s t ρ x none (some i) := (elimEE_none_some s t ρ x i).symm
        _ = elimGramE s t ρ x (elimEEmbed none) (elimEEmbed (some i)) :=
            (elimGramE_embed s t ρ x hs ht hρ hx none (some i)).symm
        _ = elimGramE s t ρ x idxZ0 (idxZ i) := by
            rw [elimEEmbed_none, elimEEmbed_some]
    · intro ℓ
      change M (Xconfig s t ρ x) idxZ0 (idxY ℓ) =
          elimGramE s t ρ x idxZ0 (idxY ℓ) +
            extendByZeroT (k := k) (elimSchurR s t ρ x) idxZ0 (idxY ℓ)
      rw [extendByZeroT_z0_left, add_zero]
      calc
        M (Xconfig s t ρ x) idxZ0 (idxY ℓ)
            = elimET s t ρ x none ℓ := rfl
        _ = elimGramE s t ρ x (elimEEmbed none) (idxY ℓ) :=
            (elimGramE_embed_y s t ρ x hs ht hρ hx none ℓ).symm
        _ = elimGramE s t ρ x idxZ0 (idxY ℓ) := by
            rw [elimEEmbed_none]
  · intro i
    refine elim_configIdx_cases
        (P := fun β =>
          M (Xconfig s t ρ x) (idxZ i) β =
            (elimGramE s t ρ x + extendByZeroT (k := k) (elimSchurR s t ρ x))
              (idxZ i) β)
        β ?_ ?_ ?_
    · change M (Xconfig s t ρ x) (idxZ i) idxZ0 =
          elimGramE s t ρ x (idxZ i) idxZ0 +
            extendByZeroT (k := k) (elimSchurR s t ρ x) (idxZ i) idxZ0
      rw [extendByZeroT_z0_right, add_zero]
      calc
        M (Xconfig s t ρ x) (idxZ i) idxZ0
            = 0 := MX_z_z0 s t ρ x i
        _ = elimEE s t ρ x (some i) none := (elimEE_some_none s t ρ x i).symm
        _ = elimGramE s t ρ x (elimEEmbed (some i)) (elimEEmbed none) :=
            (elimGramE_embed s t ρ x hs ht hρ hx (some i) none).symm
        _ = elimGramE s t ρ x (idxZ i) idxZ0 := by
            rw [elimEEmbed_some, elimEEmbed_none]
    · intro h
      change M (Xconfig s t ρ x) (idxZ i) (idxZ h) =
          elimGramE s t ρ x (idxZ i) (idxZ h) +
            extendByZeroT (k := k) (elimSchurR s t ρ x) (idxZ i) (idxZ h)
      rw [extendByZeroT_z_right, add_zero]
      calc
        M (Xconfig s t ρ x) (idxZ i) (idxZ h)
            = elimEE s t ρ x (some i) (some h) :=
              (elimEE_some_some s t ρ x i h).symm
        _ = elimGramE s t ρ x (elimEEmbed (some i)) (elimEEmbed (some h)) :=
            (elimGramE_embed s t ρ x hs ht hρ hx (some i) (some h)).symm
        _ = elimGramE s t ρ x (idxZ i) (idxZ h) := by
            rw [elimEEmbed_some, elimEEmbed_some]
    · intro ℓ
      change M (Xconfig s t ρ x) (idxZ i) (idxY ℓ) =
          elimGramE s t ρ x (idxZ i) (idxY ℓ) +
            extendByZeroT (k := k) (elimSchurR s t ρ x) (idxZ i) (idxY ℓ)
      rw [extendByZeroT_z_left, add_zero]
      calc
        M (Xconfig s t ρ x) (idxZ i) (idxY ℓ)
            = elimET s t ρ x (some i) ℓ := rfl
        _ = elimGramE s t ρ x (elimEEmbed (some i)) (idxY ℓ) :=
            (elimGramE_embed_y s t ρ x hs ht hρ hx (some i) ℓ).symm
        _ = elimGramE s t ρ x (idxZ i) (idxY ℓ) := by
            rw [elimEEmbed_some]
  · intro j
    refine elim_configIdx_cases
        (P := fun β =>
          M (Xconfig s t ρ x) (idxY j) β =
            (elimGramE s t ρ x + extendByZeroT (k := k) (elimSchurR s t ρ x))
              (idxY j) β)
        β ?_ ?_ ?_
    · change M (Xconfig s t ρ x) (idxY j) idxZ0 =
          elimGramE s t ρ x (idxY j) idxZ0 +
            extendByZeroT (k := k) (elimSchurR s t ρ x) (idxY j) idxZ0
      rw [extendByZeroT_z0_right, add_zero]
      calc
        M (Xconfig s t ρ x) (idxY j) idxZ0
            = elimTE s t ρ x j none := rfl
        _ = elimGramE s t ρ x (idxY j) (elimEEmbed none) :=
            (elimGramE_y_embed s t ρ x hs ht hρ hx j none).symm
        _ = elimGramE s t ρ x (idxY j) idxZ0 := by
            rw [elimEEmbed_none]
    · intro h
      change M (Xconfig s t ρ x) (idxY j) (idxZ h) =
          elimGramE s t ρ x (idxY j) (idxZ h) +
            extendByZeroT (k := k) (elimSchurR s t ρ x) (idxY j) (idxZ h)
      rw [extendByZeroT_z_right, add_zero]
      calc
        M (Xconfig s t ρ x) (idxY j) (idxZ h)
            = elimTE s t ρ x j (some h) := rfl
        _ = elimGramE s t ρ x (idxY j) (elimEEmbed (some h)) :=
            (elimGramE_y_embed s t ρ x hs ht hρ hx j (some h)).symm
        _ = elimGramE s t ρ x (idxY j) (idxZ h) := by
            rw [elimEEmbed_some]
    · intro ℓ
      change M (Xconfig s t ρ x) (idxY j) (idxY ℓ) =
          elimGramE s t ρ x (idxY j) (idxY ℓ) +
            extendByZeroT (k := k) (elimSchurR s t ρ x) (idxY j) (idxY ℓ)
      rw [extendByZeroT_y_y, elimGramE_y_y s t ρ x hs ht hρ hx]
      simp [elimSchurR, elimTT, submatrix_apply, elimT, Matrix.sub_apply]
end BN
