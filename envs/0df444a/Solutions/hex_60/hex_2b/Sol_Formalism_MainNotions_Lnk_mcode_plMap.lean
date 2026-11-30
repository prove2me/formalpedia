-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.mcode_plMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:00:11.26845+00:00
-- url     : https://prove2.me/submissions/ffc9d0d9-2303-4eba-9869-0e56a0d69952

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
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (D : D7) (e : Formalism.HC.Frame) (he : D.R.toFrame = e) (τ : D.what₂.Tau) :
    mcode e (plMap D e τ) = gcode _ ((D.eTau τ : D.R.Psi) : D.R.GG) := by
  have hlt : (gcode _ ((D.eTau τ : D.R.Psi) : D.R.GG)).2 < e.ord := by
    rw [← he]; exact Formalism.HC.Frame.A.val_lt _
  unfold mcode plMap
  exact Prod.ext rfl (hval_hOfNat e _ hlt)
end Formalism.MainNotions.Lnk
