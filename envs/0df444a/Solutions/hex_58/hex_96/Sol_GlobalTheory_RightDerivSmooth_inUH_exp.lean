-- Prove2me | solution 1 for GlobalTheory.RightDerivSmooth.inUH_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:02:36.234141+00:00
-- url     : https://prove2.me/submissions/410ad80c-4e1c-4fbb-9ce0-1a68f7c17db5

import Mathlib
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_29.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightDerivativeSmoothOnIndefiniteUnitaryGroup
import Theorems.hex_d7.hex_a6.Thm_GlobalTheory_RightDerivSmooth_exp_intertwine

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped ContDiff
open scoped Nat Topology
noncomputable section
open GlobalTheory GlobalTheory.RightDerivSmooth
variable {n : ℕ}
set_option backward.isDefEq.respectTransparency false
namespace GlobalTheory.RightDerivSmooth
theorem _root_.solution {H X : Matrix (Fin n) (Fin n) ℂ} (hX : Xᴴ * H + H * X = 0) (t : ℝ) :
    inUH H (NormedSpace.exp ((t : ℂ) • X)) := by
  have hY : ((t : ℂ) • X)ᴴ * H + H * ((t : ℂ) • X) = 0 := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, hX, smul_zero]
  generalize (t : ℂ) • X = Y at hY
  show (NormedSpace.exp Y)ᴴ * H * NormedSpace.exp Y = H
  have h1 : Yᴴ * H = H * (-Y) := by
    rw [Matrix.mul_neg]; exact eq_neg_of_add_eq_zero_left hY
  rw [← Matrix.exp_conjTranspose, exp_intertwine _ _ _ h1, Matrix.mul_assoc,
    ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl Y)), neg_add_cancel,
    NormedSpace.exp_zero, Matrix.mul_one]
end GlobalTheory.RightDerivSmooth
