-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GJTwo.PhkS.continuous_rows_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T15:54:34.104059+00:00
-- url     : https://prove2.me/submissions/aa0dfc89-aa99-4cad-a5e2-cf8eab746cd0

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_88.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Row1
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelBoundedCompactSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJTwo GlobalTheory.CompanionTheory.GJTwo.PhkS
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution : Continuous fun z : Fin 2 → F => what₂ z 0 := by 
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> simp [what₂] <;> fun_prop
