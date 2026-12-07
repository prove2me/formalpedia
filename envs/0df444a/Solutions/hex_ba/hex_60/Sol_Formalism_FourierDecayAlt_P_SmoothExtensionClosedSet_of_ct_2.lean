-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.of_ct
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:14:55.250831+00:00
-- url     : https://prove2.me/submissions/0158f30b-2a67-4754-9b44-1894ad4bb60f

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Set Filter Topology Metric PI.PolynomialProperness
noncomputable section
variable {k r : ℕ}
theorem solution (A : Mt k r) : Matrix.of (ct A) = (Matrix.of A)ᴴ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
