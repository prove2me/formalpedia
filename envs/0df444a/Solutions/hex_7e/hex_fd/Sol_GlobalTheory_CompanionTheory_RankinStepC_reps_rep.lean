-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinStepC.reps_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:19:00.975088+00:00
-- url     : https://prove2.me/submissions/ffa48367-d4fa-497b-b905-384d091c1c7e

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_2b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupCosetDecomposition
import Theorems.hex_94.hex_5c.Thm_GlobalTheory_CompanionTheory_RankinStepC_mem_inv_mul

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
theorem _root_.solution {ϖ : Fˣ} {B : Finset F} (h : Reps ϖ B) {t : F} (ht : t ∈ 𝒪[F]) :
    ∃ b, b ∈ B ∧ valuation F (t - b) ≤ Pv F := by
  obtain ⟨h1, -, h3⟩ := h
  obtain ⟨b, ⟨hb, hb'⟩, -⟩ := h3 t ht
  exact ⟨b, hb, (mem_inv_mul h1 _).1 hb'⟩
end GlobalTheory.CompanionTheory.RankinStepC
