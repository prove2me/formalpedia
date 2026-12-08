-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.kapJ_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:24:50.764121+00:00
-- url     : https://prove2.me/submissions/e10e61cf-a122-44e7-a4bb-dc5f69770625

import Definitions.hex_7f.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelZeroKernel
import Definitions.hex_5b.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadJOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LevelPointCoordinates
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
theorem solution (P : M.Par) (j : ℕ) : kapJ P j = levelZeroKernel P.k P.r j := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold kapJ; try unfold levelZeroKernel; try unfold P.k; first | rfl | omega | ring | norm_num | simp_all | grind)
