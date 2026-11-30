-- Prove2me | solution 1 for GlobalTheory.T.divided_power_quotient_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:57:27.236856+00:00
-- url     : https://prove2.me/submissions/62462aff-370e-4801-ac6b-267b22ed7af8

import Mathlib
import Definitions.hex_b3.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerQuotientExists
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_81.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DividedPowerQuotientExistsStatement
import Theorems.hex_59.hex_b3.Thm_GlobalTheory_CompanionTheory_PdTF_exists_dividedPowers_map_quotient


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
theorem _root_.solution : ∀ {S : Type} [CommRing S] , TF S → ∀ I J : Ideal S, PdI I → (∀ x ∈ I, x ∈ J → ∀ k : ℕ, k ≠ 0 → ∀ y : S, (k.factorial : S) * y = x ^ k → y ∈ J) → ∃ δ : DividedPowers (I.map (Ideal.Quotient.mk J)), IsPd (Ideal.Quotient.mk J) I δ := by
  first | exact @GlobalTheory.CompanionTheory.PdTF.exists_dividedPowers_map_quotient | exact GlobalTheory.CompanionTheory.PdTF.exists_dividedPowers_map_quotient | (intros; apply GlobalTheory.CompanionTheory.PdTF.exists_dividedPowers_map_quotient <;> assumption)
end _root_.GlobalTheory.T
