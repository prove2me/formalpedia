-- Prove2me | solution 1 for PositivityTheory.RgHe3.CompactOperatorsAlt.glRep_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:01:21.200959+00:00
-- url     : https://prove2.me/submissions/a681a6db-3768-4a04-85ee-73e889b37f11

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Definitions.hex_4d.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirCommutation_CommCasimirCasimirK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Module.End
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open PositivityTheory.RgHe3.CompactOperatorsAlt
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace PositivityTheory.RgHe3.CompactOperatorsAlt
theorem _root_.solution {E : Fin n → Fin n → Module.End ℂ M} (hE : IsGlRep E) (a c : Fin n) :
    E c c * E a a = E a a * E c c := by
  have h := hE c c a a
  by_cases hca : c = a
  · subst hca
    rfl
  · rw [if_neg hca, if_neg (Ne.symm hca), sub_zero] at h
    exact sub_eq_zero.mp h
end PositivityTheory.RgHe3.CompactOperatorsAlt
