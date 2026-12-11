-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.DdG.fr_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:04:18.633573+00:00
-- url     : https://prove2.me/submissions/009cace7-a73e-4e15-a815-23ce46e75931

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
import Theorems.hex_c4.hex_29.Thm_Formalism_MainNotions_Proposition5Numerics_DdG_fr_le_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
namespace Formalism.MainNotions.Proposition5Numerics.DdG
theorem _root_.solution (hm : ∀ j : ℤ, ∀ i, i + 1 < r → Fr.fr j i < Fr.fr j (i + 1)) (j : ℤ) {i k : ℕ}
    (hik : i ≤ k) (hk : k < r) : Fr.fr j i ≤ Fr.fr j k := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hik
  exact fr_le_add Fr hm j i e hk
end Formalism.MainNotions.Proposition5Numerics.DdG
