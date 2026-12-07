-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.HermitianFormFactor.cm_rmulL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:05.415624+00:00
-- url     : https://prove2.me/submissions/f935e028-7712-489b-b3c3-0a3a2cbcfef5

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_44.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaSesquilinearity
import Definitions.hex_25.hex_96.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal ComplexOrder
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HermitianFormFactor
variable {Q : Type} [Fintype Q] [DecidableEq Q]
theorem solution (A : Matrix Q Q ℂ) (X : Q → Q → ℂ) : cm (rmulL A X) = cm X * A := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
