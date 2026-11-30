-- Prove2me | solution 1 for BN.SpectralSlice.gram
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T12:45:32.823123+00:00
-- url     : https://prove2.me/submissions/2efcae12-6276-43b6-abe0-97fd142eabd4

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
import Theorems.hex_15.hex_44.Thm_BN_SpectralSlice_a_nonneg
import Theorems.hex_24.hex_61.Thm_BN_SpectralSlice_b_nonneg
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
theorem _root_.solution (i j : n) : s.X i j = s.embed i ⬝ᵥ s.embed j := by
  have ha : Real.sqrt s.a * Real.sqrt s.a = s.a := Real.mul_self_sqrt s.a_nonneg
  have hb : Real.sqrt s.b * Real.sqrt s.b = s.b := Real.mul_self_sqrt s.b_nonneg
  have hXij : s.X i j = s.a * (s.u i * s.u j) + s.b * (s.v i * s.v j) := by
    simp [s.hX, vecMulVec_apply]
  have hz : s.embed i ⬝ᵥ s.embed j =
      (Real.sqrt s.a * s.u i) * (Real.sqrt s.a * s.u j) +
        (Real.sqrt s.b * s.v i) * (Real.sqrt s.b * s.v j) := by
    simp [embed, dotProduct, Fin.sum_univ_two]
  calc
    s.X i j = s.a * (s.u i * s.u j) + s.b * (s.v i * s.v j) := hXij
    _ = (Real.sqrt s.a * Real.sqrt s.a) * (s.u i * s.u j) +
          (Real.sqrt s.b * Real.sqrt s.b) * (s.v i * s.v j) := by rw [ha, hb]
    _ = (Real.sqrt s.a * s.u i) * (Real.sqrt s.a * s.u j) +
          (Real.sqrt s.b * s.v i) * (Real.sqrt s.b * s.v j) := by ring
    _ = s.embed i ⬝ᵥ s.embed j := hz.symm
end BN.SpectralSlice
