-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.Ee_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:22:57.252759+00:00
-- url     : https://prove2.me/submissions/8aad36fd-f8e2-4caf-bf1b-c2cf3a257719

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_4f.hex_45.Thm_Formalism_MainNotions_Lnk_sum_lifts
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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
theorem _root_.solution (u : (Fm.D x (M.pt u0)).what₂.Word) :
    (Fm.L x (M.pt u0)).Ee u = (M.data N CH etaB eB ηv ev).Ee u0 u := by
  unfold SizeData₂.Ee Data.Ee
  exact sum_lifts (Fm.D x (M.pt u0)) M.m (M.hm u0)
    (fun j => ∑ w ∈ (Fm.L x (M.pt u0)).supp, SizeData₂.sz w ((Fm.L x (M.pt u0)).E u j w))
end Formalism.MainNotions.Lnk.Mod
