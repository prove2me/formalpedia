-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSPlane.measurableSet_ball
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T20:58:50.660432+00:00
-- url     : https://prove2.me/submissions/9ac3686c-31f4-443d-b416-f7cfd36053f9

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
import Theorems.hex_2b.hex_82.Thm_GlobalTheory_CompanionTheory_RSPlane_ball_eq
import Theorems.hex_e9.hex_94.Thm_GlobalTheory_RootExchangeFixed_ball_eq
import Theorems.hex_bf.hex_40.Thm_GroundTheory_LocalField_measurableSet_valBall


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
theorem _root_.solution (n : ℤ) : MeasurableSet (ball F n) := by
  rw [ball_eq]
  exact MeasurableSet.univ_pi fun _ => measurableSet_valBall n
end GlobalTheory.CompanionTheory.RSPlane
