-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QrCap.diag_exp_blockW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:43:30.822535+00:00
-- url     : https://prove2.me/submissions/081f034f-704d-42b3-8cdc-cb0a3052c005

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_2f.hex_b9.Thm_PI_HwUniqW_blockW_in
import Theorems.hex_6c.hex_81.Thm_PI_HwUniqW_blockW_in_out
import Theorems.hex_f1.hex_a1.Thm_PI_HwUniqW_blockW_out
import Theorems.hex_c1.hex_ae.Thm_PI_HwUniqW_ne_of_inB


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
namespace Formalism.FourierDecayAlt.P.QrCap
theorem _root_.solution (θ : Fin k → ℝ) :
    Matrix.diagonal (NormedSpace.exp (dθ k r θ)) = PI.UpqRep.blockW k r (Dg θ) := by
  ext i j
  rw [Matrix.diagonal_apply]
  by_cases hi : PI.HwUniqW.InB k r i
  · by_cases hj : PI.HwUniqW.InB k r j
    · rw [PI.HwUniqW.blockW_in _ hi hj]
      unfold Dg
      rw [Matrix.diagonal_apply]
      unfold PI.HwUniqW.InB at hi hj
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, if_pos rfl, Pi.coe_exp]
        unfold dθ
        rw [dif_pos hi, ← Complex.exp_eq_exp_ℂ]
      · rw [if_neg hij, if_neg]
        intro h
        apply hij
        apply Fin.ext
        have := congrArg Fin.val h
        simp only at this
        omega
    · rw [PI.HwUniqW.blockW_in_out _ hi hj, if_neg (PI.HwUniqW.ne_of_inB hi hj)]
  · rw [PI.HwUniqW.blockW_out _ hi]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos rfl, Pi.coe_exp]
      unfold dθ
      rw [dif_neg (show ¬ (r ≤ i.val ∧ i.val < r + k) from hi), NormedSpace.exp_zero]
    · rw [if_neg hij, if_neg hij]
end Formalism.FourierDecayAlt.P.QrCap
