-- Prove2me | solution 1 for CrystallineSemistableComparison.B.cl_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:00.50034+00:00
-- url     : https://prove2.me/submissions/956e0ee5-2d0b-48f0-b379-5f7314f08670

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
variable {R : Type} [CommRing R] {A : Type} [CommRing A]
namespace CrystallineSemistableComparison.B
theorem _root_.solution {m : ℕ} (f : Fin m → A) (k : Fin m) (S : Finset (Fin m)) :
    ∃ c, f k * ∏ j ∈ S, f j = c * ∏ j ∈ insert k S, f j := by
  by_cases hk : k ∈ S
  · rw [Finset.insert_eq_of_mem hk]; exact ⟨f k, rfl⟩
  · rw [Finset.prod_insert hk]; exact ⟨1, (one_mul _).symm⟩
end CrystallineSemistableComparison.B
