-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.index_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:20:36.945927+00:00
-- url     : https://prove2.me/submissions/41531469-36bf-4de6-bbc9-4064e7c07cf5

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames
variable {K : Type} [Field K]
variable {d : ℕ}
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (c : Composition d) (j : Fin d) (p : Fin c.length)
    (h1 : c.sizeUpTo p ≤ j) (h2 : (j : ℕ) < c.sizeUpTo (p + 1)) : c.index j = p := by
  apply Fin.ext
  have hq1 := c.sizeUpTo_index_le j
  have hq2 := c.lt_sizeUpTo_index_succ j
  rw [Fin.val_succ] at hq2
  rcases lt_trichotomy (c.index j : ℕ) p with h | h | h
  · exfalso
    have := c.monotone_sizeUpTo (show (c.index j : ℕ) + 1 ≤ (p : ℕ) from h)
    omega
  · exact h
  · exfalso
    have := c.monotone_sizeUpTo (show (p : ℕ) + 1 ≤ (c.index j : ℕ) from h)
    omega
end Formalism.MainNotions.BesselShellMomentBounds
