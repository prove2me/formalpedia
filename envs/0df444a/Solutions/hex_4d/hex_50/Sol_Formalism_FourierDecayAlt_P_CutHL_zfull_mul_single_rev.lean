-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutHL.zfull_mul_single_rev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:34:43.251218+00:00
-- url     : https://prove2.me/submissions/711dd746-a267-4f65-92f0-42895a549ae7

import Definitions.hex_6c.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftRuleLevelPoint
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
import Theorems.hex_74.hex_b5.Thm_Formalism_FourierDecayAlt_P_CutHL_zfull_mul_single_last
import Theorems.hex_86.hex_08.Thm_Formalism_FourierDecayAlt_P_CutHL_single_last_mul_w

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
variable {j : ℕ}
namespace Formalism.FourierDecayAlt.P.CutHL
theorem _root_.solution (W : Matrix (Fin j) (Fin j) ℂ) (σ : ℂ) :
    zfull W σ * Matrix.single (Fin.last j) (Fin.last j).rev (1 : ℂ) =
      σ • Matrix.single (Fin.last j) (Fin.last j).rev (1 : ℂ) := by
  rw [← single_last_mul_w, ← Matrix.mul_assoc, zfull_mul_single_last, Matrix.smul_mul]
end Formalism.FourierDecayAlt.P.CutHL
