-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HeckeCosets.hecke_diagonal_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:34:42.878482+00:00
-- url     : https://prove2.me/submissions/ae3bb16c-8c7c-4695-83f3-5cc86f59d477

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HeckeCosets
open Ad3 Ad3.R
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
theorem solution (ϖ : Fˣ) :
    (dg2 1 ϖ : Matrix (Fin 2) (Fin 2) F) = !![1, 0; 0, (ϖ : F)] := by 
  rfl
