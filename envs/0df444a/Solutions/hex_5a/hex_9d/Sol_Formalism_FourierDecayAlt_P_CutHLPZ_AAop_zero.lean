-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHLPZ.AAop_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:11:47.242613+00:00
-- url     : https://prove2.me/submissions/971a1ad9-ec13-43ba-aec9-1389e44d2af2

import Definitions.hex_14.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHL2
import Definitions.hex_f8.hex_a4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLPlusZeroOfParts
import Theorems.hex_8f.hex_bb.Thm_Formalism_FourierDecayAlt_P_CutHLPZ_qminorOp_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutHLPZ
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.LevelPointCoordinates Formalism.FourierDecayAlt.P.CutHL
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.CutHLPZ
theorem _root_.solution (h : 0 ≤ r) (u : ℂ) (f : Q.Mx k r → E) (g : Q.Mx k r) : C3.AAop k r 0 h u f g = f g := by
  unfold C3.AAop
  rw [Fintype.sum_unique, if_pos (Subsingleton.strictMono _), Matrix.det_isEmpty, one_smul, qminorOp_zero]
end Formalism.FourierDecayAlt.P.CutHLPZ
