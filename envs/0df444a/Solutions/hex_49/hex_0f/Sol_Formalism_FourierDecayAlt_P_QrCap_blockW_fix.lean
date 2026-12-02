-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.blockW_fix
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:19:56.605096+00:00
-- url     : https://prove2.me/submissions/54402ab4-3c4c-43cd-94a0-a509a1508da7

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.QrCap
variable {k r : ℕ}
theorem _root_.solution (h : Matrix (Fin k) (Fin k) ℂ) {l : Fin (2 * r + k + 1)} (hl : ¬ PI.HwUniqW.InB k r l) :
    PI.UpqRep.blockW k r h *ᵥ bvec l = bvec l  := by
  funext i
  unfold PI.HwUniqW.InB at hl
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single l]
  · have hbl : bvec l l = 1 := by simp [bvec]
    rw [hbl, mul_one]
    unfold PI.UpqRep.blockW
    by_cases hi : r ≤ i.val ∧ i.val < r + k
    · have hne : i ≠ l := by intro h; subst h; exact hl hi
      simp [hi, hl, bvec, Pi.single_apply, hne]
    · simp [hi, bvec, Pi.single_apply, eq_comm]
  · intro j _ hj
    simp [bvec, Pi.single_apply, hj]
  · intro h; exact absurd (Finset.mem_univ _) h

