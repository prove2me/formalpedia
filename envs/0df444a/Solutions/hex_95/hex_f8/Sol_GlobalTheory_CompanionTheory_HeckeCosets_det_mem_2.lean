-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HeckeCosets.det_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:35:30.364558+00:00
-- url     : https://prove2.me/submissions/5db29eb6-e58f-474f-8ce0-c93fc97a11f2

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
namespace GlobalTheory.CompanionTheory.HeckeCosets
theorem _root_.solution {M : Matrix (Fin 2) (Fin 2) F} (hM : ∀ i j, M i j ∈ 𝒪[F]) : M.det ∈ 𝒪[F] := by
  rw [Matrix.det_fin_two]
  exact sub_mem (mul_mem (hM _ _) (hM _ _)) (mul_mem (hM _ _) (hM _ _))
end GlobalTheory.CompanionTheory.HeckeCosets
