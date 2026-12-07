-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.LevelPointCoordinates.kapJ_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T10:46:44.511057+00:00
-- url     : https://prove2.me/submissions/d5f5bd51-06ab-4782-ab49-fb1d9e262338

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
