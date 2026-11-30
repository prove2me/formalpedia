-- Prove2me | solution 1 for Formalism.MainNotions.BesselShellMomentBounds.theorem_B_second_bound_ge_64
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:34:46.441021+00:00
-- url     : https://prove2.me/submissions/a45700ca-01e2-4540-9e43-e4b3e929d96e

import Definitions.hex_58.hex_7a.Def_Formalism_FlagUnipotentLattices_AlgebraicIdentityHigherDegree
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_af.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RotatedWeightedBound
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Theorems.hex_56.hex_4a.Thm_Formalism_MainNotions_BesselShellMomentBounds_theorem_B_second_bound_64

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.BesselShellMomentBounds
open Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.BasicNotions Formalism.HermitianLatticeCounting.ExpansionTerms Formalism.MainNotions.S.Pv.Frames
namespace Formalism.MainNotions.BesselShellMomentBounds
theorem _root_.solution (D : D7) (C : ℝ) (hC : 64 ≤ C) : Formalism.MainNotions.OnePlaceEstimates.PathWeightComponents D C := by
  intro T T' hT hT'
  refine (theorem_B_second_bound_64 D T T' hT hT').trans ?_
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (by norm_num) hC _
end Formalism.MainNotions.BesselShellMomentBounds
