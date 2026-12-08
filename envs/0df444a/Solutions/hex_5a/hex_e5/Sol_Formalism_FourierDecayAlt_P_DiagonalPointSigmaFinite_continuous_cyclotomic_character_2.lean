-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.DiagonalPointSigmaFinite.continuous_cyclotomic_character
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:06:07.92461+00:00
-- url     : https://prove2.me/submissions/50056112-ce75-44e0-b51e-4a0370561987

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_7f.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StationaryPhaseEstimates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.DiagonalPointSigmaFinite
open Formalism.FourierDecayAlt.G Matrix MeasureTheory Filter Topology
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
theorem solution : Continuous chi0 := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold chi0; first | fun_prop | continuity | measurability | simp_all | aesop)
