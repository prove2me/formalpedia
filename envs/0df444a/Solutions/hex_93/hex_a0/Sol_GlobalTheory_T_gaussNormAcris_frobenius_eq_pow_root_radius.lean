-- Prove2me | solution 1 for GlobalTheory.T.gaussNormAcris_frobenius_eq_pow_root_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:53:37.70473+00:00
-- url     : https://prove2.me/submissions/0d7fbd29-78e3-47b0-adde-78b831761c86

import Mathlib
import Definitions.hex_b4.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocyclePartialSumIterateSucc
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_a0.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CocyclePartialSumIterateSuccStatement
import Theorems.hex_fa.hex_f3.Thm_GlobalTheory_PMon_Gauss_gC_phi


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
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (ρ : ℝ), (l : ℝ)⁻¹ ≤ ρ → ρ < 1 → ∀ x : Formalism.Per.Acris l, gC l ρ (φc l x) = gC l (ρ ^ ((1 : ℝ) / l)) x ^ l := by
  first | exact @GlobalTheory.PMon.Gauss.gC_phi | exact GlobalTheory.PMon.Gauss.gC_phi | (intros; apply GlobalTheory.PMon.Gauss.gC_phi <;> assumption)
end _root_.GlobalTheory.T
