-- Prove2me | solution 1 for BN.isCompletelyPositive_add_sum_pairs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:00:09.121232+00:00
-- url     : https://prove2.me/submissions/40e0f25e-dba2-4e7d-a1ab-a17614af6486

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_f0.hex_9d.Def_BN_M_Elim
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_20.hex_d0.Thm_BN_IsCompletelyPositive_add_smul_sub_single
import Theorems.hex_3f.hex_43.Thm_BN_mem_offDiagLt
import Theorems.hex_10.hex_6e.Thm_BN_eq_of_lt_pair
import Theorems.hex_4e.hex_0f.Thm_BN_weightedLaplacian_sum_apply_of_ne
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_f9.hex_e5.Thm_BN_yVec_one
import Theorems.hex_00.hex_60.Thm_BN_yVec_zero
import Theorems.hex_1f.hex_54.Thm_BN_z0_one
import Theorems.hex_b0.hex_45.Thm_BN_z0_zero
import Theorems.hex_19.hex_4c.Thm_BN_zVec_one
import Theorems.hex_34.hex_bc.Thm_BN_zVec_zero
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.posPart_apply
attribute [local simp] BN.row3_one
attribute [local simp] BN.row3_two
attribute [local simp] BN.row3_zero
attribute [local simp] BN.v_one
attribute [local simp] BN.v_two
attribute [local simp] BN.v_zero
attribute [local simp] BN.yVec_one
attribute [local simp] BN.yVec_zero
attribute [local simp] BN.z0_one
attribute [local simp] BN.z0_zero
attribute [local simp] BN.zVec_one
attribute [local simp] BN.zVec_zero


attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxY_ne_idxZ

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
variable {n : Type*} [Fintype n] [DecidableEq n]
variable [LinearOrder n]
namespace BN
theorem _root_.solution {C : Matrix n n ℝ} (hC : IsCompletelyPositive C)
    (ℓ : n → n → ℝ) (s : Finset (n × n)) (hs : s ⊆ offDiagLt)
    (hℓ : ∀ p ∈ s, 0 ≤ ℓ p.1 p.2) (hslack : ∀ p ∈ s, ℓ p.1 p.2 ≤ C p.1 p.2) :
    IsCompletelyPositive
      (C + ∑ p ∈ s, ℓ p.1 p.2 • vecMulVec (e p.1 - e p.2) (e p.1 - e p.2)) := by
  revert hℓ hslack hs
  refine s.induction_on ?empty ?insert
  · intro _ _ _
    simpa using hC
  · intro p s hps ih hs hℓ hslack
    have hp : p ∈ offDiagLt := hs (Finset.mem_insert_self _ _)
    have hplt : p.1 < p.2 := mem_offDiagLt.1 hp
    have hpne : p.1 ≠ p.2 := hplt.ne
    have hs' : s ⊆ offDiagLt := (Finset.subset_insert p s).trans hs
    have hℓ' : ∀ q ∈ s, 0 ≤ ℓ q.1 q.2 := fun q hq => hℓ q (Finset.mem_insert_of_mem hq)
    have hslack' : ∀ q ∈ s, ℓ q.1 q.2 ≤ C q.1 q.2 :=
      fun q hq => hslack q (Finset.mem_insert_of_mem hq)
    rw [Finset.sum_insert hps, add_comm (ℓ p.1 p.2 • _), ← add_assoc]
    refine (ih hs' hℓ' hslack').add_smul_sub_single hpne (hℓ p (Finset.mem_insert_self _ _)) ?_
    have hcur :
        (C + ∑ q ∈ s, ℓ q.1 q.2 • vecMulVec (e q.1 - e q.2) (e q.1 - e q.2)) p.1 p.2 =
          C p.1 p.2 := by
      simp only [Matrix.add_apply]
      have : (∑ q ∈ s, ℓ q.1 q.2 • vecMulVec (e q.1 - e q.2) (e q.1 - e q.2)) p.1 p.2 = 0 := by
        refine weightedLaplacian_sum_apply_of_ne s hs' ℓ hpne fun q hq hpair => ?_
        have hqlt : q.1 < q.2 := mem_offDiagLt.1 (hs' hq)
        have := eq_of_lt_pair hqlt hplt hpair
        exact hps (by simpa [Prod.ext_iff.mpr this] using hq)
      simp [this]
    simpa [hcur] using hslack p (Finset.mem_insert_self _ _)
end BN
