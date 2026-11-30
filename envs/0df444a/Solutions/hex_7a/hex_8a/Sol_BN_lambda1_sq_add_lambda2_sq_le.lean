-- Prove2me | solution 1 for BN.lambda1_sq_add_lambda2_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T14:11:54.645704+00:00
-- url     : https://prove2.me/submissions/0ba00a6a-6532-4e3a-b55d-0df626757bdb

import Definitions.hex_c3.hex_0d.Def_BN_Definition
import Definitions.hex_13.hex_57.Def_BN_Spectral_Interlace
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Definitions.hex_02.hex_89.Def_BN_Main
import Theorems.hex_d3.hex_a2.Thm_BN_F_adjMatrix_eq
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
import Theorems.hex_0d.hex_02.Thm_BN_inner_adjMatrix_self
import Theorems.hex_41.hex_6d.Thm_BN_posPart_apply
import Theorems.hex_7e.hex_4f.Thm_BN_row3_one
import Theorems.hex_d4.hex_d7.Thm_BN_row3_two
import Theorems.hex_fe.hex_48.Thm_BN_row3_zero
import Theorems.hex_e6.hex_7a.Thm_BN_v_one
import Theorems.hex_1f.hex_cc.Thm_BN_v_two
import Theorems.hex_f1.hex_1b.Thm_BN_v_zero
import Theorems.hex_0c.hex_d9.Thm_BN_weighted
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
open BN
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BN
theorem _root_.solution
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V]
    (hG : G ≠ ⊤) :
    lambda1 G ^ 2 + lambda2 G ^ 2 ≤
      2 * (1 - 1 / (G.cliqueNum : ℝ)) * (G.edgeFinset.card : ℝ) := by
  rw [← F_adjMatrix_eq G hG]
  have hnn : ∀ i j, (0 : ℝ) ≤ G.adjMatrix ℝ i j := by
    intro i j
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  have hdiag : ∀ i, G.adjMatrix ℝ i i = 0 := by
    intro i
    simp [SimpleGraph.adjMatrix_apply]
  have hsupp : ∀ i j, ¬ G.Adj i j → G.adjMatrix ℝ i j = 0 := by
    intro i j h
    simp [SimpleGraph.adjMatrix_apply, h]
  calc
    F (G.isHermitian_adjMatrix ℝ)
        ≤ turanFactor G * inner (G.adjMatrix ℝ) (G.adjMatrix ℝ) :=
      weighted (G.isHermitian_adjMatrix ℝ) hnn hdiag hsupp
    _ = 2 * (1 - 1 / (G.cliqueNum : ℝ)) * (G.edgeFinset.card : ℝ) := by
      rw [turanFactor, inner_adjMatrix_self]
      ring
end BN
