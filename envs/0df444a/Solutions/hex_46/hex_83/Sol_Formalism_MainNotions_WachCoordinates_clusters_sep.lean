-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.clusters_sep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:03:58.563472+00:00
-- url     : https://prove2.me/submissions/f48f9750-2177-47fc-9eb8-f3c054873bdf

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_2f.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcIffLocalOfAdmissible
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_06.hex_01.Def_Formalism_GaussValuationBounds_NokLemmaCVal
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_8d.hex_43.Def_Formalism_DistinguishedUnitIdeals_DescentLemmasAllHold
import Definitions.hex_e5.hex_36.Def_Formalism_SharpRestriction_LevelLetterCocycles_BoundedNumeratorPowerSummability

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution {n : ℕ} {j : ℕ} {thick : ZMod n → Prop} (h : Clusters j thick) :
    ∀ a : ZMod n, thick a → ∀ k : ℕ, 1 ≤ k → k ≤ j → thick (a - k) →
      ∀ k' : ℕ, 1 ≤ k' → k' ≤ j → ¬ thick (a - k - k') := by
  intro a ha k hk1 hkj hak k' hk1' hkj'
  rcases h a ha with h0 | ⟨d, hd1, hdj, -, hrest⟩
  · exact absurd hak (h0 k hk1 hkj)
  · have hkd : k = d := by
      by_contra hne
      exact hrest k hk1 (by omega) hne hak
    subst hkd
    have := hrest (k + k') (by omega) (by omega) (by omega)
    rwa [Nat.cast_add, ← sub_sub] at this
end Formalism.MainNotions.WachCoordinates
