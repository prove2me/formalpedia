-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.qr_dOpLin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:08:32.690511+00:00
-- url     : https://prove2.me/submissions/b958153f-3ecf-4d72-9b71-4c21d8415531

import Definitions.hex_7e.hex_ba.Def_Formalism_HermitianCurvature_FrameExists2
import Definitions.hex_ba.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftDerivativeCurves
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_db.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LieBracketMultiplication
import Theorems.hex_fd.hex_82.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_dOp_smul
import Theorems.hex_93.hex_b2.Thm_Formalism_FourierDecayAlt_P_LieBracketMultiplication_pi_exp_add
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution (hT : Formalism.FourierDecayAlt.Qr.Trotter) (hM : Formalism.FourierDecayAlt.Qr.TrotterMx) (hP : Formalism.FourierDecayAlt.Qr.PiExp) :
    Formalism.FourierDecayAlt.Qr.DOpLin := by
  intro W _ _ _ k r z π hπ X Y hX hY
  refine ⟨?_, fun s => LieBracketMultiplication.dOp_smul hπ hX s⟩
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (dOp π X + dOp π Y) (0 : ℝ)
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
  have e : (fun t : ℝ => π (NormedSpace.exp ((t : ℂ) • (X + Y)))) =
      fun t : ℝ => NormedSpace.exp (t • (dOp π X + dOp π Y)) :=
    funext (LieBracketMultiplication.pi_exp_add hT hM hP hπ hX hY)
  show deriv (fun t : ℝ => π (NormedSpace.exp ((t : ℂ) • (X + Y)))) 0 = _
  rw [e]
  exact h.deriv
end Formalism.FourierDecayAlt.P
