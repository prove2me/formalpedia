-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.sum_TT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:24:33.827309+00:00
-- url     : https://prove2.me/submissions/b1772839-20d7-45af-ab4b-5cb90066d996

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr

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
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (i : Fm.Ix x) (F : ℕ → ℝ) :
    ∑ t : (Fm.D x i).host.TT, F (t : (Fm.D x i).R.A).val = ∑ τ : ↥(Fm.TTn x), F τ.1 :=
  Equiv.sum_comp (eqTT Fm x i) (fun τ => F τ.1)
end Formalism.MainNotions.Lnk
