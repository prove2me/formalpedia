-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBO.continuous_fsv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:16:32.515592+00:00
-- url     : https://prove2.me/submissions/d48611e1-6cda-4d34-9d07-010bbd8d9f01

import Definitions.hex_33.hex_a6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingDecay
import Definitions.hex_d8.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordCorrespondence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBO
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P5
theorem solution (s : ℂ) : Continuous (fun t : ℂ => fsv s t) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold fsv; first | fun_prop | continuity | measurability | simp_all | aesop)
