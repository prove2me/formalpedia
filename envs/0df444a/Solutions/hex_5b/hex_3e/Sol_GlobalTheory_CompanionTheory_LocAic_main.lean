-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocAic.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:34:38.585329+00:00
-- url     : https://prove2.me/submissions/59a5c4eb-5479-47b0-8319-fbf68dd403bd

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_9f.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalizationPreservesClosedness
import Theorems.hex_d0.hex_8c.Thm_GlobalTheory_CompanionTheory_LocAic_local_of_val
import Theorems.hex_2f.hex_f1.Thm_GlobalTheory_CompanionTheory_LocAic_local_away_of_val
import Theorems.hex_ab.hex_a4.Thm_GlobalTheory_CompanionTheory_LocAic_aic_away

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocAic
namespace GlobalTheory.CompanionTheory.LocAic
theorem _root_.solution : ∀ {S : Type} [CommRing S] (ϖ : S),
    (Val ϖ → Loc S ∧ Loc (Localization.Away ϖ)) ∧ (Aic S → Aic (Localization.Away ϖ)) := by
  intro S _ ϖ
  refine ⟨fun hV => ⟨?_, ?_⟩, fun hA => aic_away ϖ hA⟩
  · unfold Loc
    exact fun f => local_of_val ϖ hV f
  · unfold Loc
    exact fun f => local_away_of_val ϖ hV f
end GlobalTheory.CompanionTheory.LocAic
