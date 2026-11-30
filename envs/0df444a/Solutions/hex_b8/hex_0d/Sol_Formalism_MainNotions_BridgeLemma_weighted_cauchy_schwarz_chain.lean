-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.weighted_cauchy_schwarz_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:54:45.212064+00:00
-- url     : https://prove2.me/submissions/9ead1339-a40a-481d-ab8e-18794789438a

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
import Theorems.hex_1b.hex_52.Thm_Formalism_MainNotions_BridgeLemma_cauchy_schwarz_weighted_tsum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {Cls Pt : Type} (wC : Cls → ℝ≥0∞) (t a : Cls → Pt → ℝ≥0∞) (nu J W M : Pt → ℝ≥0∞)
    (h0 : ∀ γ, W γ ≠ 0) (ht : ∀ γ, W γ ≠ ⊤)
    (h1 : ∀ c γ, t c γ ^ 2 ≤ nu γ * a c γ * J γ)
    (h2 : ∀ γ, nu γ * ∑' c, wC c * a c γ ≤ M γ) :
    ∑' c, wC c * (∑' γ, t c γ) ^ 2 ≤ (∑' γ, (W γ)⁻¹) * ∑' γ, W γ * M γ * J γ := by
  have step : ∀ c, wC c * (∑' γ, t c γ) ^ 2 ≤
      (∑' γ, (W γ)⁻¹) * ∑' γ, wC c * (W γ * (nu γ * a c γ * J γ)) := by
    intro c
    calc wC c * (∑' γ, t c γ) ^ 2 ≤ wC c * ((∑' γ, (W γ)⁻¹) * ∑' γ, W γ * t c γ ^ 2) :=
          mul_le_mul' le_rfl (cauchy_schwarz_weighted_tsum _ _ h0 ht)
      _ ≤ wC c * ((∑' γ, (W γ)⁻¹) * ∑' γ, W γ * (nu γ * a c γ * J γ)) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun γ => mul_le_mul' le_rfl (h1 c γ)))
      _ = (∑' γ, (W γ)⁻¹) * ∑' γ, wC c * (W γ * (nu γ * a c γ * J γ)) := by
          rw [ENNReal.tsum_mul_left]; ring
  calc ∑' c, wC c * (∑' γ, t c γ) ^ 2
      ≤ ∑' c, (∑' γ, (W γ)⁻¹) * ∑' γ, wC c * (W γ * (nu γ * a c γ * J γ)) := ENNReal.tsum_le_tsum step
    _ = (∑' γ, (W γ)⁻¹) * ∑' γ, ∑' c, wC c * (W γ * (nu γ * a c γ * J γ)) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
    _ = (∑' γ, (W γ)⁻¹) * ∑' γ, W γ * (nu γ * ∑' c, wC c * a c γ) * J γ := by
        congr 1
        refine tsum_congr fun γ => ?_
        have : ∀ c, wC c * (W γ * (nu γ * a c γ * J γ)) = (W γ * nu γ * J γ) * (wC c * a c γ) := fun c => by ring
        simp_rw [this]
        rw [ENNReal.tsum_mul_left]; ring
    _ ≤ (∑' γ, (W γ)⁻¹) * ∑' γ, W γ * M γ * J γ :=
        mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun γ =>
          mul_le_mul' (mul_le_mul' le_rfl (h2 γ)) le_rfl)
end Formalism.MainNotions.BridgeLemma
