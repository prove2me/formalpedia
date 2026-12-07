-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSPlane.key_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:20:37.324164+00:00
-- url     : https://prove2.me/submissions/7ffdfebf-4b6c-4492-adee-58ad6ede9edb

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_29.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerPureTensorFormula
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_71.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergSeventhOfSecond
import Theorems.hex_a3.hex_eb.Thm_GlobalTheory_CompanionTheory_RSPlane_mul_integral_chF
import Theorems.hex_ac.hex_35.Thm_GlobalTheory_CompanionTheory_TateFE_first_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R Ad3.SchwartzSpaceL2
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSPlane
theorem _root_.solution {ψ : AddChar F Circle} (hψ : IsStd ψ) {C : ℂ} (hC0 : C ≠ 0)
    (hC : ∀ G : F → ℂ, ∫ a : Fˣ, G a * mp a 1 ∂multHaar F = C * ∫ t, G t ∂selfDualMeasure ψ)
    {χ : Fˣ →* ℂˣ} (hχ : IsUnit1 χ) {g : F → ℂ} (hg : g ∈ schwartzBruhat F) {s : ℂ} (hs : Strip s) :
    ∫ t, localFourier (selfDualMeasure ψ) ψ g t * chF χ⁻¹ (-s) t ∂selfDualMeasure ψ =
      gam ψ χ s * ∫ t, g t * chF χ (s - 1) t ∂selfDualMeasure ψ := by
  have h1 := mul_integral_chF hC (localFourier (selfDualMeasure ψ) ψ g) χ⁻¹ (1 - s)
  have h2 := mul_integral_chF hC g χ s
  have h3 := GlobalTheory.CompanionTheory.TateFE.first_form hψ hχ hg hs.1 hs.2
  have e : (1 - s - 1 : ℂ) = -s := by ring
  rw [e] at h1
  apply mul_left_cancel₀ hC0
  rw [h1, h3, ← h2]
  ring
end GlobalTheory.CompanionTheory.RSPlane
