-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.sand_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:11:42.751267+00:00
-- url     : https://prove2.me/submissions/984d8583-e78b-4966-bcd8-8715fbeb52ef

import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Definitions.hex_7e.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsSmoothExt
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX
import Definitions.hex_3d.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AutomorphicInSphericalLevel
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
theorem _root_.solution : Continuous fun q : (Wp →L[ℂ] Wp) × (Wq →L[ℂ] Wq) => sand q.1 q.2 := by
  have h1 : Continuous fun q : (Wp →L[ℂ] Wp) × (Wq →L[ℂ] Wq) => ContinuousLinearMap.compL ℂ Wq Wp Wp q.1 :=
    (ContinuousLinearMap.compL ℂ Wq Wp Wp).continuous.comp continuous_fst
  have h2 : Continuous fun q : (Wp →L[ℂ] Wp) × (Wq →L[ℂ] Wq) => (ContinuousLinearMap.compL ℂ Wq Wq Wp).flip q.2 :=
    (ContinuousLinearMap.compL ℂ Wq Wq Wp).flip.continuous.comp continuous_snd
  exact h1.clm_comp h2
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
