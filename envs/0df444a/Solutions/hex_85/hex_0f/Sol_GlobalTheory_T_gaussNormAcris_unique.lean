-- Prove2me | solution 1 for GlobalTheory.T.gaussNormAcris_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:23:06.461747+00:00
-- url     : https://prove2.me/submissions/ab34a85c-8112-4365-a349-38cea3dbbca3

import Mathlib
import Definitions.hex_71.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisUnique
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_da.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaussNormAcrisUniqueStatement
import Theorems.hex_25.hex_24.Thm_GlobalTheory_PMon_Gauss_isGauss_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (ρ : ℝ) (N N' : Formalism.Per.Acris l → ℝ), (l : ℝ)⁻¹ ≤ ρ → ρ < 1 → IsGauss l ρ N → IsGauss l ρ N' → N = N' := by
  first | exact @GlobalTheory.PMon.Gauss.isGauss_unique | exact GlobalTheory.PMon.Gauss.isGauss_unique | (intros; apply GlobalTheory.PMon.Gauss.isGauss_unique <;> assumption)
end _root_.GlobalTheory.T
