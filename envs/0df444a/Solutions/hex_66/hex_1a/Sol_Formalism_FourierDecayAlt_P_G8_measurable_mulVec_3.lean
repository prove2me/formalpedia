-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P.G8.measurable_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:39:26.464161+00:00
-- url     : https://prove2.me/submissions/857250f1-930b-4e6d-b90b-bea00d234252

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
theorem solution (d : ℕ) (W : Matrix (Fin d) (Fin d) ℂ) :
    Measurable (fun x : Fin d → ℂ => W *ᵥ x) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
