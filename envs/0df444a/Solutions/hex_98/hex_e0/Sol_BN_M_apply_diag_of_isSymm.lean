-- Prove2me | solution 1 for BN.M_apply_diag_of_isSymm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T11:25:22.327393+00:00
-- url     : https://prove2.me/submissions/b7b4506d-2962-4542-a91c-bc0e99ecf402

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_e2.hex_56.Thm_BN_laplacianCoeff_add_of_isSymm
import Theorems.hex_53.hex_f0.Thm_BN_vecMulVec_edge_diag
import Theorems.hex_aa.hex_1e.Thm_BN_M_apply
import Theorems.hex_7b.hex_a8.Thm_BN_cVec_one
import Theorems.hex_c6.hex_db.Thm_BN_cVec_two
import Theorems.hex_20.hex_ba.Thm_BN_cVec_zero
import Theorems.hex_7d.hex_48.Thm_BN_configExtendx_castSucc
import Theorems.hex_ec.hex_be.Thm_BN_configExtendx_last
import Theorems.hex_b4.hex_c1.Thm_BN_idxY_eq_iff
import Theorems.hex_cd.hex_10.Thm_BN_idxY_ne_idxZ
import Theorems.hex_7b.hex_2f.Thm_BN_idxY_ne_idxZ0
import Theorems.hex_aa.hex_92.Thm_BN_idxZ_eq_iff
import Theorems.hex_a8.hex_56.Thm_BN_idxZ_ne_idxZ0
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
import Theorems.hex_5c.hex_37.Thm_P2M_BN_configExtend__castSucc_089b21209123
import Theorems.hex_e6.hex_b4.Thm_P2M_BN_configExtend__last_25fc774a4db8
attribute [local simp] BN.cVec_one
attribute [local simp] BN.cVec_two
attribute [local simp] BN.cVec_zero
attribute [local simp] BN.configExtendx_castSucc
attribute [local simp] BN.configExtendx_last
attribute [local simp] BN.idxY_eq_iff
attribute [local simp] BN.idxY_ne_idxZ
attribute [local simp] BN.idxY_ne_idxZ0
attribute [local simp] BN.idxZ_eq_iff
attribute [local simp] BN.idxZ_ne_idxZ0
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
attribute [local simp] P2M_BN_configExtend__castSucc_089b21209123
attribute [local simp] P2M_BN_configExtend__last_25fc774a4db8



set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
namespace BN
theorem _root_.solution (X : Matrix n n ℝ) (hX : X.IsSymm) (i : n) :
    M X i i =
      X i i * X i i +
        ∑ j : n, if i ≠ j ∧ X i j < 0 then (X i j) ^ 2 else 0 := by
  rw [M_apply]
  congr 1
  have hterm (p q : n) :
      laplacianCoeff X p q * vecMulVec (e p - e q) (e p - e q) i i =
        if p ≠ q ∧ (p = i ∨ q = i) then laplacianCoeff X p q else 0 := by
    rw [vecMulVec_edge_diag]
    split_ifs <;> simp
  have hdecomp (p q : n) :
      (if p ≠ q ∧ (p = i ∨ q = i) then laplacianCoeff X p q else 0) =
        (if p = i ∧ q ≠ i then laplacianCoeff X i q else 0) +
          (if q = i ∧ p ≠ i then laplacianCoeff X p i else 0) := by
    by_cases hp : p = i
    · by_cases hq : q = i
      · simp [hp, hq]
      · simp [hp, hq]
        exact fun h => (hq h.symm).elim
    · by_cases hq : q = i
      · have hne : p ≠ q := fun h => hp (h.trans hq)
        simp [hp, hq]
      · simp [hp, hq]
  simp_rw [hterm, hdecomp, Finset.sum_add_distrib]
  have hL : ∑ p : n, ∑ q : n,
        (if p = i ∧ q ≠ i then laplacianCoeff X i q else 0) =
      ∑ j : n, if i ≠ j then laplacianCoeff X i j else 0 := by
    rw [Fintype.sum_eq_single i]
    · simp [ne_comm]
    · intro p hp
      simp [hp]
  have hR : ∑ p : n, ∑ q : n,
        (if q = i ∧ p ≠ i then laplacianCoeff X p i else 0) =
      ∑ j : n, if i ≠ j then laplacianCoeff X j i else 0 := by
    have hswap :
        ∑ p : n, ∑ q : n, (if q = i ∧ p ≠ i then laplacianCoeff X p i else 0) =
          ∑ q : n, ∑ p : n, (if q = i ∧ p ≠ i then laplacianCoeff X p i else 0) :=
      Finset.sum_comm
    rw [hswap, Fintype.sum_eq_single i]
    · simp [ne_comm]
    · intro q hq
      simp [hq]
  rw [hL, hR, ← Finset.sum_add_distrib]
  refine Fintype.sum_congr _ _ fun j => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, laplacianCoeff_add_of_isSymm X hX]
end BN
