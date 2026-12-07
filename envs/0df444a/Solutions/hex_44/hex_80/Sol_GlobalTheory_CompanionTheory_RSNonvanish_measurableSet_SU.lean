-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSNonvanish.measurableSet_SU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:17:20.064084+00:00
-- url     : https://prove2.me/submissions/bb1c5334-60d4-4368-9ae5-a0db0d0c8a66

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a7.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalNonvanishing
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
open MeasureTheory Matrix Filter Topology GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSNonvanish
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSNonvanish
theorem _root_.solution (L : ℤ) : MeasurableSet (SU L : Set Fˣ) :=
  (measurableEmbedding_units_val.measurable.sub measurable_const) (measurableSet_valBall L)
end GlobalTheory.CompanionTheory.RSNonvanish
