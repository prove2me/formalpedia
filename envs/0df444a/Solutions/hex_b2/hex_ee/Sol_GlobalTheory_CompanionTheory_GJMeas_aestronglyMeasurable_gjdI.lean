-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJMeas.aestronglyMeasurable_gjdI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:22:55.661947+00:00
-- url     : https://prove2.me/submissions/0e4f3b28-c405-4718-921a-7b32841d7e00

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Definitions.hex_b9.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhdEqPhk
import Definitions.hex_0d.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableGodementJacquetDual
import Theorems.hex_43.hex_8d.Thm_GlobalTheory_CompanionTheory_GJMeas_continuous_of_rightInvariant
import Theorems.hex_d6.hex_56.Thm_GlobalTheory_CompanionTheory_GJMeas_continuous_gjdI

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJMeas
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJMeas
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F Circle),
    IsStd ψ → ∀ (ω : Fˣ →* ℂˣ) (G : (Fˣ →* ℂˣ) → ℂ → ℂ) (V' : Submodule ℂ (GL (Fin 2) F → ℂ)),
    IsUnit1 ω → WhT ψ⁻¹ ω G V' → ∀ W ∈ V', ∀ μ : Fˣ →* ℂˣ, IsUnit1 μ → ∀ Φ, SB2 Φ → ∀ s : ℂ,
    AEStronglyMeasurable (gjdI ψ Φ W ω μ s) (LFS.hG ψ) := by
  intro F _ _ _ _ _ _ ψ hψ ω G V' hω hV W hWV μ hμ Φ hΦ s
  obtain ⟨U, hU⟩ := hV.smooth W hWV
  exact (continuous_gjdI ψ hψ.1 Φ hΦ W (continuous_of_rightInvariant W U hU) ω μ hω.1 hμ.1
    s).aestronglyMeasurable
end GlobalTheory.CompanionTheory.GJMeas
