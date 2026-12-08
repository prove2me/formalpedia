-- Prove2me | solution 3 for Formalism.FourierDecayAlt.P5.coordinate_extension_glue
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:43:44.485866+00:00
-- url     : https://prove2.me/submissions/e72ce2a3-4614-4597-94aa-8ba1813c7249

import Definitions.hex_5d.hex_b1.Def_Formalism_HermitianCurvature_CompositeFormulaOfDensities
import Definitions.hex_92.hex_d0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HsInnerAddSmulRight
import Definitions.hex_a3.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelIntegrandAestronglyMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd
variable {r : ℕ}
theorem solution (i : Fin (r + 1)) (c : Fin r → ℂ) (a : Cf r i) : glue 0 c (coordinateExtension i c a) = glue i c a := by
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
  | (try unfold glue; try unfold coordinateExtension; first | rfl | omega | ring | norm_num | simp_all | grind)
