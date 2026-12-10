-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSPlane.measurable_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T13:52:57.914327+00:00
-- url     : https://prove2.me/submissions/d4188420-9a56-4a8a-819d-ff3d84585ce9

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSPlane
theorem _root_.solution : Measurable fun z : Fˣ => (![0, (z : F)] : Fin 2 → F) := by
  refine measurable_pi_lambda _ fun j => ?_
  fin_cases j
  · exact measurable_const
  · exact measurableEmbedding_units_val.measurable
end GlobalTheory.CompanionTheory.RSPlane
