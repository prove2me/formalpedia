-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.sand_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:52:32.810147+00:00
-- url     : https://prove2.me/submissions/2efa62cc-12ff-45a8-a603-b7b65aa572e6

import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Mathlib.Tactic
set_option maxHeartbeats 1000000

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
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
theorem _root_.solution (A : Wp →L[ℂ] Wp) (B' : Wq →L[ℂ] Wq) (hA : ‖A‖ ≤ 1) (hB : ‖B'‖ ≤ 1) :
    ‖sand A B'‖ ≤ 1  := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun T => ?_)
  have e : Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.sand A B' T = A.comp (T.comp B') := rfl
  rw [e, one_mul]
  refine (A.opNorm_comp_le _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) hA).trans ?_
  exact (T.opNorm_comp_le B').trans (mul_le_of_le_one_right (norm_nonneg _) hB)

