-- Prove2me | solution 1 for GlobalTheory.T.etale_surjective_local_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:09:44.174468+00:00
-- url     : https://prove2.me/submissions/dbc3a06a-9217-485a-ae33-2804b7fd9790

import Mathlib
import Definitions.hex_7d.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleSurjectiveLocalSection
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_de.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleSurjectiveLocalSectionStatement
import Theorems.hex_27.hex_e9.Thm_GlobalTheory_CompanionTheory_EtaleSections_exists_secOn_of_etale_surjective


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
theorem _root_.solution : ∀ {S : Type} [CommRing S] , Aic S → Loc S → ∀ (Y : Scheme.{0}) (f : Y ⟶ Spec (CommRingCat.of S)), Etale f → Surjective f → ∀ m : Ideal S, m.IsMaximal → ∃ e : S, IsIdempotentElem e ∧ e ∉ m ∧ SecOn f e := by
  first | exact @GlobalTheory.CompanionTheory.EtaleSections.exists_secOn_of_etale_surjective | exact GlobalTheory.CompanionTheory.EtaleSections.exists_secOn_of_etale_surjective | (intros; apply GlobalTheory.CompanionTheory.EtaleSections.exists_secOn_of_etale_surjective <;> assumption)
end _root_.GlobalTheory.T
