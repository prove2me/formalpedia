-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.sc_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:37:07.346482+00:00
-- url     : https://prove2.me/submissions/36b6efe9-aeb8-41c6-9c9f-225eff0b7be2

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_2f.hex_22.Thm_Formalism_MainNotions_Lnk_scale_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
variable {eps : ℝ} (Fm : FamP eps) (x : ℝ)
variable {x}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (hx : Fm.x1 < x) (i i' : Fm.Ix x) : (Fm.L x i).sc = (Fm.L x i').sc :=
  scale_ext _ _ ((Fm.L_x x i hx).trans (Fm.L_x x i' hx).symm) ((Fm.L_eps x i).trans (Fm.L_eps x i').symm)
    ((Fm.L_J x i).trans (Fm.L_J x i').symm)
end Formalism.MainNotions.Lnk
