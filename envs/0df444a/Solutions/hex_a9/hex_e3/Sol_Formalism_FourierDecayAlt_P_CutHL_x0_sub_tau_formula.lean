-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.x0_sub_tau_formula
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:33:19.740824+00:00
-- url     : https://prove2.me/submissions/465669c9-66b3-4434-ab09-546eb382bbfa

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
import Theorems.hex_99.hex_25.Thm_Formalism_FourierDecayAlt_P_CutHL_zfull_sub
import Theorems.hex_e7.hex_26.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_level_point_eq_block_three
import Theorems.hex_02.hex_a1.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_smul_block_three
import Theorems.hex_a8.hex_ac.Thm_Formalism_FourierDecayAlt_P_LevelPointCoordinates_zfull_conjTranspose_inv
import Theorems.hex_ce.hex_a2.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_add
import Theorems.hex_26.hex_ab.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_add__8ea151141307
import Theorems.hex_63.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P_LevelPointCoordinates_castM_smul__6fc5c99835dc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHL
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.LevelPointCoordinates
variable {k r j : ℕ}
theorem solution (hj : j + 1 ≤ r) {Z : Matrix (Fin j) (Fin j) ℂ} (hZ : Z.det ≠ 0) {τ τ' : ℂ} (hτ : τ ≠ 0)
    (hτ' : τ' ≠ 0) (γ : B.Mat k (r - (j + 1))) :
    x0 k r j hj Z τ' γ = x0 k r j hj Z τ γ + (τ' - τ) • M1 k r j hj +
      ((star τ')⁻¹ - (star τ)⁻¹) • M2 k r j hj := by
  rw [level_point_eq_block_three, level_point_eq_block_three, zfull_conjTranspose_inv hZ hτ', zfull_conjTranspose_inv hZ hτ,
    zfull_sub _ (star τ')⁻¹ (star τ)⁻¹, zfull_sub Z τ' τ]
  unfold M1 M2
  rw [← castM_smul', ← castM_smul', ← castM_add', ← castM_add', smul_block_three, smul_block_three, Ux4.block3_add, Ux4.block3_add]
  congr 1
  congr 1 <;> simp only [smul_zero, add_zero, zero_add, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.mul_smul]
