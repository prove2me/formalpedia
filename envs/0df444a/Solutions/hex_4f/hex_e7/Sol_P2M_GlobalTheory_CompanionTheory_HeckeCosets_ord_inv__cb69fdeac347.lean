-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_HeckeCosets_ord_inv__cb69fdeac347
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:03:56.234962+00:00
-- url     : https://prove2.me/submissions/67fa4b42-f547-4236-8a6e-b7d072d2601f

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1b.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetRepresentatives
import Theorems.hex_b0.hex_5c.Thm_P2M_GlobalTheory_CompanionTheory_HeckeCosets_ord_one__bc7a77df5b43
import Theorems.hex_6c.hex_2f.Thm_GroundTheory_LocalField_ord_mul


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
theorem _root_.solution {x : F} (hx : x ≠ 0) : ord x⁻¹ = - ord x := by
  have h := ord_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, ord_one'] at h
  omega
end GlobalTheory.CompanionTheory.HeckeCosets
