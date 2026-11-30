-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.exists_eq_Ico_of_mem_windows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:09:48.715137+00:00
-- url     : https://prove2.me/submissions/25f77bb7-b305-4b07-8130-c3fc67cae0f3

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
theorem _root_.solution {g h : ℕ} {w : Finset ℤ} (hw : w ∈ wins g h) :
    ∃ (a : ℤ) (k : ℕ), w = Finset.Ico a (a + (k : ℤ)) ∧ -(2 * h : ℤ) ≤ a ∧ k ≤ 3 * g ∧
      a + (k : ℤ) ≤ 2 * h + 1 := by
  unfold wins at hw
  rw [Finset.mem_image] at hw
  obtain ⟨p, hp, rfl⟩ := hw
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hp
  exact ⟨p.1, p.2, rfl, hp.1.1.1, by omega, hp.2⟩
end Formalism.MainNotions.WachCoordinates
