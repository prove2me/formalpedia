-- Prove2me | solution 1 for GlobalTheory.T.lintegral_flagSizeDensity_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:46:22.338457+00:00
-- url     : https://prove2.me/submissions/d62a4bd9-9e98-4f14-a24d-87390696e881

import Mathlib
import Definitions.hex_90.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFlagSizeDensityLeOne
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_24.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFlagSizeDensityLeOneStatement
import Theorems.hex_9f.hex_5e.Thm_GlobalTheory_DensityIntegral_lintegral_dens_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n f a : ℕ) (j : Fin a → ℕ), 1 ≤ f → (∀ i, 1 ≤ j i) → 2 * ∑ i, j i + 1 ≤ n → ∫⁻ τ in simplexH a, ENNReal.ofReal (dens n f j τ) ≤ 1 := by
  first | exact @GlobalTheory.DensityIntegral.lintegral_dens_le_one | exact GlobalTheory.DensityIntegral.lintegral_dens_le_one | (intros; apply GlobalTheory.DensityIntegral.lintegral_dens_le_one <;> assumption)
end _root_.GlobalTheory.T
