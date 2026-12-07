-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.B2x5.dual_base_vector_eq_single
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:15:41.140578+00:00
-- url     : https://prove2.me/submissions/f2a438eb-8680-43ff-875a-abf48471f1bd

import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ENNReal NNReal
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.B2x5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2
theorem solution (k r' : ℕ) : es0 k r' = Pi.single (iL k r') 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
