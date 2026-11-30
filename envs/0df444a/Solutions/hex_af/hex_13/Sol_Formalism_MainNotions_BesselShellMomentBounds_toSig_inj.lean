-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.toSig_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:41:13.087645+00:00
-- url     : https://prove2.me/submissions/bf8f84b3-1452-4757-aa19-06eab7921de7

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_fd.hex_a0.Thm_Formalism_MainNotions_BesselShellMomentBounds_ofSig_toSig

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
theorem _root_.solution : Function.Injective (toSig (K := K) (d := d)) := by
  intro γ γ' h
  apply Subtype.ext
  rw [← ofSig_toSig γ, ← ofSig_toSig γ', h]
end Formalism.MainNotions.BesselShellMomentBounds
