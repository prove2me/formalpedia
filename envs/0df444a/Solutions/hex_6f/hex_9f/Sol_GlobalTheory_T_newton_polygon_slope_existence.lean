-- Prove2me | solution 1 for GlobalTheory.T.newton_polygon_slope_existence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:50:15.520565+00:00
-- url     : https://prove2.me/submissions/c133ca2d-236d-42cd-9ad3-be28e7a12235

import Mathlib
import Definitions.hex_2f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonPolygonSlopeExistence
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_61.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewtonPolygonSlopeExistenceStatement
import Theorems.hex_68.hex_47.Thm_GlobalTheory_CompanionTheory_NewtonSlope_first_slope


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {S : Type} [CommRing S] (ϖ : S), Dich ϖ → Roots ϖ → ∀ (q : ℕ → S) (d M : ℕ), 0 < d → q d = 1 → q 0 ∣ ϖ ^ M → ∃ c : S, (∀ i, 1 ≤ i → i ≤ d → q 0 ∣ q i * c ^ i) ∧ ∃ i, 1 ≤ i ∧ i ≤ d ∧ q i * c ^ i ∣ q 0 := by
  first | exact @GlobalTheory.CompanionTheory.NewtonSlope.first_slope | exact GlobalTheory.CompanionTheory.NewtonSlope.first_slope | (intros; apply GlobalTheory.CompanionTheory.NewtonSlope.first_slope <;> assumption)
end _root_.GlobalTheory.T
