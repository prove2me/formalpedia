-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.sand_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:34:48.06594+00:00
-- url     : https://prove2.me/submissions/a3ab7815-0c1e-4d82-ad91-2578ff402450

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
import Theorems.hex_99.hex_da.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_sand_apply
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp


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
namespace Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
theorem _root_.solution (A : Wp →L[ℂ] Wp) (B' : Wq →L[ℂ] Wq) (hA : ‖A‖ ≤ 1) (hB : ‖B'‖ ≤ 1) :
    ‖sand A B'‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun X => ?_)
  rw [sand_apply, one_mul]
  calc ‖A.comp (X.comp B')‖ ≤ ‖A‖ * ‖X.comp B'‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖X‖ * ‖B'‖) :=
        mul_le_mul hA (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ ‖X‖ := by nlinarith [norm_nonneg X, norm_nonneg B']
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
