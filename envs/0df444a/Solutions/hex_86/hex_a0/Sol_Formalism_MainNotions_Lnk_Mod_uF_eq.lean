-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.uF_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:22:50.77273+00:00
-- url     : https://prove2.me/submissions/89f9a2d3-6894-4139-aae2-c000451a1b43

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_31.hex_86.Thm_Formalism_MainNotions_Lnk_Mod_s_eq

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
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
open Formalism.MainNotions.Lnk.Mod
variable (M : Mod Fm x) (hx : Fm.x1 < x) (u0 : M.e.A)
variable (N : ℕ) (CH etaB eB : ℝ) (ηv ev : M.e.A → ℝ)
namespace Formalism.MainNotions.Lnk.Mod
theorem _root_.solution : (M.data N CH etaB eB ηv ev).uF u0 =
    uFrame (Fm.D x (M.pt u0)).div.Nu (Fm.D x (M.pt u0)).div.h := by
  unfold Data.uF uFrame
  rw [M.s_eq u0 N CH etaB eB ηv ev]
  rfl
end Formalism.MainNotions.Lnk.Mod
