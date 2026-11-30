-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SecRules.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:32:36.983256+00:00
-- url     : https://prove2.me/submissions/1104c940-d503-46ff-a48b-6c8263454d85

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_dd.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionOverIdempotentProperties
import Theorems.hex_c0.hex_d1.Thm_GlobalTheory_CompanionTheory_SecRules_secOn_zero
import Theorems.hex_87.hex_5b.Thm_GlobalTheory_CompanionTheory_SecRules_secOn_mul
import Theorems.hex_da.hex_59.Thm_GlobalTheory_CompanionTheory_SecRules_section_of_secOn_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecRules
namespace GlobalTheory.CompanionTheory.SecRules
theorem _root_.solution : ∀ {S : Type} [CommRing S] (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of S)),
    SecOn f 0 ∧ (∀ e e' : S, SecOn f e → SecOn f (e * e')) ∧
      (SecOn f 1 → ∃ s : Spec (CommRingCat.of S) ⟶ Y, s ≫ f = 𝟙 _) := by
  intro S _ Y f
  exact ⟨secOn_zero Y f, fun e e' h => secOn_mul e e' h, section_of_secOn_one⟩
end GlobalTheory.CompanionTheory.SecRules
