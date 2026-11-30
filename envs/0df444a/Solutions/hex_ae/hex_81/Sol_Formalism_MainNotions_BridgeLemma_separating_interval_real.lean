-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.separating_interval_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:32.446139+00:00
-- url     : https://prove2.me/submissions/519facaa-faf2-4966-b027-e165aa7a2924

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped nonZeroDivisors
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (v Δ x y : ℝ) (hΔ : 5 ≤ Δ)
    (hxy : (x = v - 1 / 2 - Δ ∧ y = v - 1 / 2 - 0) ∨ (x = v - 1 / 2 - 0 ∧ y = v - 1 / 2 - Δ)) :
    x ≠ y ∧ 5 / 2 - v ≤ Δ / 2 - v ∧ min (-x) (-y) < 5 / 2 - v ∧ Δ / 2 - v < max (-x) (-y) ∧
      ∀ z ∈ Set.Icc (5 / 2 - v) (Δ / 2 - v), 2 ≤ |z + x| ∧ 2 ≤ |z + y| := by
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun h => by linarith, by linarith, min_lt_iff.2 (Or.inr (by linarith)),
      lt_max_iff.2 (Or.inl (by linarith)), fun z hz => ⟨?_, ?_⟩⟩
    · rw [le_abs]
      right
      linarith [hz.2]
    · rw [le_abs]
      left
      linarith [hz.1]
  · refine ⟨fun h => by linarith, by linarith, min_lt_iff.2 (Or.inl (by linarith)),
      lt_max_iff.2 (Or.inr (by linarith)), fun z hz => ⟨?_, ?_⟩⟩
    · rw [le_abs]
      left
      linarith [hz.1]
    · rw [le_abs]
      right
      linarith [hz.2]
end Formalism.MainNotions.BridgeLemma
