-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBC.continuous_psiG
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:17:20.280153+00:00
-- url     : https://prove2.me/submissions/3b57b127-288f-4ee3-83b6-73b0d1cf3907

import Definitions.hex_71.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCHerg
import Definitions.hex_70.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanBoundsLimits
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_80.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AverageOne
import Definitions.hex_2c.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
theorem solution (g : ℝ) (l : ℂ) : Continuous (psiG g l) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold psiG; first | fun_prop | continuity | measurability | simp_all | aesop)
