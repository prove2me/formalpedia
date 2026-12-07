-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUAssembled.schwartz_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:38:57.545076+00:00
-- url     : https://prove2.me/submissions/9ce9a82b-784c-4bcc-8fee-d4d9db2e2924

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_92.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegenerateTermsVanish
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentOfParts
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUAssembled
namespace GlobalTheory.CompanionTheory.PerUAssembled
theorem _root_.solution (f : Sw) (n : ℕ) :
    ∃ C : ℝ, ∀ m ≤ n, ∀ X : M23, (1 + ‖X‖) ^ n * ‖iteratedFDeriv ℝ m f X‖ ≤ C :=
  ⟨2 ^ n * (Finset.Iic (n, n)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) f, fun m hm X =>
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (n, n)) le_rfl hm f X⟩
end GlobalTheory.CompanionTheory.PerUAssembled
