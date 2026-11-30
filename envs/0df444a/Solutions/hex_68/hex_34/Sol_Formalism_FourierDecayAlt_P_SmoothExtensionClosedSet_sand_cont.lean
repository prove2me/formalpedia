-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.sand_cont
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:52:33.294067+00:00
-- url     : https://prove2.me/submissions/cdfeb08f-0a74-4dcc-8165-86f4c23de9ab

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
theorem _root_.solution : Continuous fun q : (Wp →L[ℂ] Wp) × (Wq →L[ℂ] Wq) => sand q.1 q.2  := by
  unfold Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.sand
  have h1 : Continuous fun q : (Wp →L[ℂ] Wp) × (Wq →L[ℂ] Wq) => ContinuousLinearMap.compL ℂ Wq Wp Wp q.1 :=
    (ContinuousLinearMap.compL ℂ Wq Wp Wp).continuous.comp continuous_fst
  have h2 : Continuous fun q : (Wp →L[ℂ] Wp) × (Wq →L[ℂ] Wq) => (ContinuousLinearMap.compL ℂ Wq Wq Wp).flip q.2 :=
    (ContinuousLinearMap.compL ℂ Wq Wq Wp).flip.continuous.comp continuous_snd
  have h3 := (ContinuousLinearMap.compL ℂ (Wq →L[ℂ] Wp) (Wq →L[ℂ] Wp) (Wq →L[ℂ] Wp)).continuous.comp h1
  exact h3.clm_apply h2

