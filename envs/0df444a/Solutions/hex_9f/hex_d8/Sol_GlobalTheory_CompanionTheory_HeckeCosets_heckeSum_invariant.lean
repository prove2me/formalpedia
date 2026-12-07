-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HeckeCosets.heckeSum_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:42:32.187491+00:00
-- url     : https://prove2.me/submissions/6c544086-be34-4e1c-bcb9-34f19e02133d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
import Theorems.hex_37.hex_d3.Thm_GlobalTheory_CompanionTheory_HeckeCosets_sum_eq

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
theorem _root_.solution : Ad3.R.C0 := by
  intro F _ _ _ _ _ _ _ _ f hf ϖ B ϖ' B' hR hR' x hx g
  exact sum_eq hR hR' f hf hx g
end GlobalTheory.CompanionTheory.HeckeCosets
