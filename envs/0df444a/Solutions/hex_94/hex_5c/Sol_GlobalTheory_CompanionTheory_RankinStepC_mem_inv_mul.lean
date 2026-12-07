-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinStepC.mem_inv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:06:11.745582+00:00
-- url     : https://prove2.me/submissions/12c0bc92-eb08-4a26-8663-195204cd39ad

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
import Theorems.hex_32.hex_2d.Thm_GlobalTheory_CompanionTheory_RankinStepC_Pv_pos
import Theorems.hex_0f.hex_64.Thm_GlobalTheory_CompanionTheory_RankinStepC_val_of_ord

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
open GroundTheory.Automorphic.GLnLocal (integralGL mem_integralGL_iff uniformizer irreducible_uniformizer)
open ValuativeRel IsLocalRing
open scoped ValuativeRel
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinStepC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinStepC
theorem _root_.solution {ϖ : Fˣ} (h : ord (ϖ : F) = 1) (y : F) :
    ((ϖ⁻¹ : Fˣ) : F) * y ∈ 𝒪[F] ↔ valuation F y ≤ Pv F := by
  rw [Valuation.mem_integer_iff, map_mul, Units.val_inv_eq_inv_val, map_inv₀, val_of_ord h]
  exact inv_mul_le_one₀ Pv_pos
end GlobalTheory.CompanionTheory.RankinStepC
