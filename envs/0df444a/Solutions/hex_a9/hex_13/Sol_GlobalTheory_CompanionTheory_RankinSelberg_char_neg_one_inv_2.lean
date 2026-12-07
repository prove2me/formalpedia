-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RankinSelberg.char_neg_one_inv
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:29:32.813404+00:00
-- url     : https://prove2.me/submissions/a2aa7b3a-77af-41d6-a1b6-24cfadf7baee

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_02.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
theorem solution (μ : Fˣ →* ℂˣ) : (μ (-1))⁻¹ = μ (-1) := by 
  rw [← map_inv]
  simp
