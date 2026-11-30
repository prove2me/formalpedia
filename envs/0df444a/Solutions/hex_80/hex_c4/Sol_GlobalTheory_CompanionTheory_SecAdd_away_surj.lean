-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SecAdd.away_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:27:55.841729+00:00
-- url     : https://prove2.me/submissions/fa639e75-0980-4ece-83d6-8db9d21bcab6

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_5c.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionOrthogonalIdempotentSum
import Theorems.hex_3c.hex_9a.Thm_GlobalTheory_CompanionTheory_SecAdd_away_self_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open CategoryTheory.Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecAdd
variable {S : Type} [CommRing S]
namespace GlobalTheory.CompanionTheory.SecAdd
theorem _root_.solution {e : S} (he : IsIdempotentElem e) :
    Function.Surjective (algebraMap S (Localization.Away e)) := by
  intro b
  obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj (Submonoid.powers e) b
  obtain ⟨n, hn⟩ := s.2
  refine ⟨x, ?_⟩
  have : algebraMap S (Localization.Away e) (s : S) = 1 := by
    rw [← hn, map_pow, away_self_eq_one he, one_pow]
  simp only [this, mul_one] at hx
  exact hx.symm
end GlobalTheory.CompanionTheory.SecAdd
