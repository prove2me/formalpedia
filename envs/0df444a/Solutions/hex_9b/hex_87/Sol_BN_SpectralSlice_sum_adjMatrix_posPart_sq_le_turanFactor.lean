-- Prove2me | solution 1 for BN.SpectralSlice.sum_adjMatrix_posPart_sq_le_turanFactor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T13:53:38.428478+00:00
-- url     : https://prove2.me/submissions/19199c54-30d5-4c73-8fc9-e83d377ecf1f

import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_45.hex_44.Def_BN_M_Main
import Definitions.hex_25.hex_a9.Def_BN_MS_Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_c5.hex_f8.Def_BN_Spectral_Weighted
import Theorems.hex_a3.hex_7f.Thm_BN_SpectralSlice_posSemidef
import Theorems.hex_e3.hex_23.Thm_BN_SpectralSlice_inner_X_X
import Theorems.hex_c5.hex_a3.Thm_BN_SpectralSlice_isCompletelyPositive_M
import Theorems.hex_91.hex_fa.Thm_BN_IsCompletelyPositive_isHermitian
import Theorems.hex_d8.hex_bd.Thm_BN_IsCompletelyPositive_posSemidef
import Theorems.hex_5b.hex_7c.Thm_BN_M_apply_of_ne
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
import Theorems.hex_a1.hex_20.Thm_BN_inner_adjMatrix_le_turanFactor_inner
import Theorems.hex_15.hex_3d.Thm_BN_inner_eq_sum
import Theorems.hex_71.hex_f0.Thm_BN_inner_ones_M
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
open BN
open Matrix Module WithLp Submodule
open scoped InnerProductSpace Matrix
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
variable [Nontrivial n]
open BN.SpectralSlice
variable {hB : B.IsHermitian} {hnn : ∀ i j, 0 ≤ B i j}
variable (s : SpectralSlice hB hnn)
namespace BN.SpectralSlice
theorem _root_.solution {G : SimpleGraph n} [DecidableRel G.Adj] :
    ∑ i, ∑ j, G.adjMatrix ℝ i j * (posPart s.X i j) ^ 2 ≤ turanFactor G * F hB := by
  letI : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  have hXsymm : s.X.IsSymm := isHermitian_iff_isSymm.mp s.posSemidef.isHermitian
  have hsum : inner (G.adjMatrix ℝ) (M s.X) =
      ∑ i, ∑ j, G.adjMatrix ℝ i j * (posPart s.X i j) ^ 2 := by
    rw [inner_eq_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      simp [SimpleGraph.adjMatrix_apply]
    · rw [M_apply_of_ne s.X hXsymm hij]
  have hMS : inner (G.adjMatrix ℝ) (M s.X) ≤
      turanFactor G * inner (of fun _ _ => (1 : ℝ)) (M s.X) :=
    inner_adjMatrix_le_turanFactor_inner s.isCompletelyPositive_M
  have hJ : inner (of fun _ _ => (1 : ℝ)) (M s.X) = F hB := by
    rw [show (of fun _ _ => (1 : ℝ)) = ones from rfl, inner_ones_M, s.inner_X_X]
  rw [← hsum]
  exact hMS.trans_eq (by rw [hJ])
end BN.SpectralSlice
