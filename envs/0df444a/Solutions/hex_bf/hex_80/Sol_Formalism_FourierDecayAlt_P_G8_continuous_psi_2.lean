-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.G8.continuous_psi
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:07:25.463475+00:00
-- url     : https://prove2.me/submissions/04588478-ac5c-4848-8361-d59e6d357c8c

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_af.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnitaryInvariantGaussian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt.G Matrix MeasureTheory Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.G8
theorem solution (β : ℂ) : Continuous (psi β) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold psi; first | fun_prop | continuity | measurability | simp_all | aesop)
