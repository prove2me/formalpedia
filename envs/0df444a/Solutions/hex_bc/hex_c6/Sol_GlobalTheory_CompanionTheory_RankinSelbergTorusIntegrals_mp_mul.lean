-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals.mp_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T12:01:08.592872+00:00
-- url     : https://prove2.me/submissions/63fafc8b-bdd2-4092-9c2c-155a8114f3e4

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_af.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergThirdOfSecondFourth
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
open Ad3 Ad3.R
open scoped ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergTorusIntegrals
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
theorem solution (a b : Fˣ) (w : ℂ) : mp (a * b) w = mp a w * mp b w := by 
  simp only [mp, Units.val_mul, modulus_mul, NNReal.coe_mul, Complex.ofReal_mul]
  exact Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _) w
