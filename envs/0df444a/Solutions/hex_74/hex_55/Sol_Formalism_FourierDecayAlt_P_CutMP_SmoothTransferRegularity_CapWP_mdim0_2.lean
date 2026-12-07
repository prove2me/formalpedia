-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP.mdim0
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:40:21.479761+00:00
-- url     : https://prove2.me/submissions/898705cc-2f8d-4dcb-a8d9-793137a013fd

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_15.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SinglePairFinsuppEqIff
import Theorems.hex_0f.hex_9e.Thm_Formalism_FourierDecayAlt_P_JFxB_mdim0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CapWP
variable {k r : ℕ}
theorem solution (k r : ℕ) : Q.mdim k r 0 = 2 * r + k + 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
