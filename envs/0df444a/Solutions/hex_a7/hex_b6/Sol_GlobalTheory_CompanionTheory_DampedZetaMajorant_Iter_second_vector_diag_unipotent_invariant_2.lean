-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter.second_vector_diag_unipotent_invariant
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T01:46:31.081165+00:00
-- url     : https://prove2.me/submissions/46c4166f-f895-407e-a1cd-39591999d11e

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_60.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Th
import Definitions.hex_5f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegrandEqIteratedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.DampedZetaMajorant.Iter
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
theorem solution (t : Fˣ) (x : F) (h : GL (Fin 2) F) :
    e2r (dg2 t 1 * (uni2 x * h)) = e2r h := by 
  ext j
  fin_cases j <;> simp [e2r, dg2, uni2, Matrix.vecMul, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
