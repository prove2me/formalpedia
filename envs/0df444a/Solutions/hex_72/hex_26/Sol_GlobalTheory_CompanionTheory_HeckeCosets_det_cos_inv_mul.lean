-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeCosets.det_cos_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:05:32.770653+00:00
-- url     : https://prove2.me/submissions/47393475-65d5-4a1d-a7c9-bdaca7ea149f

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
import Theorems.hex_01.hex_53.Thm_GlobalTheory_CompanionTheory_HeckeCosets_cos_some_inv_mul
import Theorems.hex_cf.hex_2a.Thm_GlobalTheory_CompanionTheory_HeckeCosets_cos_none_inv_mul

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
theorem _root_.solution (ϖ : Fˣ) (i : Option F) (M : GL (Fin 2) F) :
    (((cos ϖ i)⁻¹ * M : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F).det =
      (ϖ : F)⁻¹ * (M : Matrix (Fin 2) (Fin 2) F).det := by
  cases i with
  | none => rw [cos_none_inv_mul, Matrix.det_fin_two_of, Matrix.det_fin_two]; ring
  | some b => rw [cos_some_inv_mul, Matrix.det_fin_two_of, Matrix.det_fin_two]; ring
end GlobalTheory.CompanionTheory.HeckeCosets
