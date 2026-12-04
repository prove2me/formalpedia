-- Prove2me | solution 1 for GlobalTheory.PMon.Gauss.isGauss_gC_target
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:06:03.791172+00:00
-- url     : https://prove2.me/submissions/5baa14e5-8fed-423e-9275-8a58af624df0

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGaussNormExtensionAcris
import Definitions.hex_6e.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaussGCTarget
import Theorems.hex_c6.hex_d0.Thm_GlobalTheory_PMon_Gauss_isGauss_gC_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Gauss
namespace GlobalTheory.PMon.Gauss
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (ρ : ℝ), (l : ℝ)⁻¹ ≤ ρ → ρ < 1 → IsGauss l ρ (gC l ρ) :=
  fun l _ ρ h0 h1 => isGauss_gC_of_le l ρ h0 h1
end GlobalTheory.PMon.Gauss
