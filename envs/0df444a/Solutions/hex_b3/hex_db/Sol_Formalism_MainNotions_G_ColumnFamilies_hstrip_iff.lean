-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.hstrip_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:18:55.106068+00:00
-- url     : https://prove2.me/submissions/d8a3944f-22b7-4e35-9d5f-75f4c5957268

import Definitions.hex_16.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestPathFrom
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_01.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IndexOffRange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution {n : ℕ} (nu mu : Fin n → ℤ) (b : ℕ) :
    Formalism.InvariantFactorPaths.GelfandTsetlinBases.HStrip mu nu b ↔ Formalism.MainNotions.G.HStrip nu mu b := by
  unfold Formalism.InvariantFactorPaths.GelfandTsetlinBases.HStrip Formalism.MainNotions.G.HStrip
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · constructor
    · intro h a ha
      exact h a ⟨a.1 + 1, ha⟩ rfl
    · intro h m m' hm
      have hlt : m.1 + 1 < n := by rw [hm]; exact m'.2
      have : m' = ⟨m.1 + 1, hlt⟩ := Fin.ext hm.symm
      rw [this]; exact h m hlt
  · rw [Finset.sum_sub_distrib]
end Formalism.MainNotions.G.ColumnFamilies
