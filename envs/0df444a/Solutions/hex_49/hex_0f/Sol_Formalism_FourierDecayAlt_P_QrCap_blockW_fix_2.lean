-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.QrCap.blockW_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:11:21.242298+00:00
-- url     : https://prove2.me/submissions/3f4a9888-7c97-4ba6-8cba-ad317e3bcfda

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_6a.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightUniqueness_UnitaryOfBlockWMem
import Definitions.hex_75.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SingleMulVecOne
import Theorems.hex_1a.hex_8d.Thm_Formalism_FourierDecayAlt_P_B2x3_mulVec_bvec
import Theorems.hex_39.hex_09.Thm_Formalism_FourierDecayAlt_P_Qx8_mulVec_bvec
import Theorems.hex_0d.hex_45.Thm_Formalism_FourierDecayAlt_Q_EabGlW_mulVec_bvec
import Theorems.hex_a8.hex_2f.Thm_Formalism_FourierDecayAlt_Q_QRR_mulVec_bvec
import Theorems.hex_24.hex_17.Thm_Formalism_QuantumDeterminants_BruhatBigCell_mulVec_bvec
import Theorems.hex_6c.hex_81.Thm_PI_HwUniqW_blockW_in_out
import Theorems.hex_f1.hex_a1.Thm_PI_HwUniqW_blockW_out
import Theorems.hex_c1.hex_ae.Thm_PI_HwUniqW_ne_of_inB
import Theorems.hex_ff.hex_75.Thm_PI_IsotropicReflections_mulVec_bvec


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
theorem _root_.solution (h : Matrix (Fin k) (Fin k) ℂ) {l : Fin (2 * r + k + 1)} (hl : ¬ PI.HwUniqW.InB k r l) :
    PI.UpqRep.blockW k r h *ᵥ bvec l = bvec l := by
  funext i
  rw [Qx8.mulVec_bvec]
  by_cases hi : PI.HwUniqW.InB k r i
  · rw [PI.HwUniqW.blockW_in_out _ hi hl]
    simp only [bvec, Pi.single_apply]
    rw [if_neg (PI.HwUniqW.ne_of_inB hi hl)]
  · rw [PI.HwUniqW.blockW_out _ hi]
    simp only [bvec, Pi.single_apply]
end Formalism.FourierDecayAlt.P.QrCap
