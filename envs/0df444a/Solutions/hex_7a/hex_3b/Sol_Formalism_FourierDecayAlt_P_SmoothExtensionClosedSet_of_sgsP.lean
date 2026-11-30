-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.of_sgsP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T17:21:54.874162+00:00
-- url     : https://prove2.me/submissions/28c27c6e-e6a8-45dd-94b2-1a23e92ee16c

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
import Theorems.hex_13.hex_5c.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_of_mm
import Theorems.hex_e3.hex_fe.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_of_hinvM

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
namespace Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
theorem _root_.solution {p : B.SS k r} (h1 : Matrix.of p.1.1 ∈ B.GV k r) (h2 : Matrix.of p.1.2 ∈ B.GV k r) (g : Mt k r) :
    Matrix.of (sgsP p g) = B.sgs p (Matrix.of g) := by
  rw [sgsP, of_mm, of_mm, of_mm, of_mm, of_hinvM h1, of_hinvM h2]
  rfl
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
