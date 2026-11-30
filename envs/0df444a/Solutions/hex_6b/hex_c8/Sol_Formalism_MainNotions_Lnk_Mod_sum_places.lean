-- Prove2me | solution 1 for Formalism.MainNotions.Lnk.Mod.sum_places
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:13:43.497325+00:00
-- url     : https://prove2.me/submissions/c3cf0f86-9842-4a35-bb78-6b94067dd719

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_0f.hex_34.Thm_Formalism_MainNotions_Lnk_sum_PhiSet
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_e8.hex_97.Thm_Formalism_MainNotions_Lnk_Mod_w_plMap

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
variable (M : Mod Fm x)
namespace Formalism.MainNotions.Lnk.Mod
theorem _root_.solution (u0 : M.e.A) (j : Fin M.m) (F : ℝ → ℝ) :
    ∑ ρ : Fin M.f, F (M.w u0 j (M.eP ρ).1) = ∑ τ : (Fm.D x (M.pt u0)).what₂.Tau, F (wj (Fm.D x (M.pt u0)) (j.val + 1) τ) := by
  rw [Equiv.sum_comp M.eP (fun g => F (M.w u0 j g.1)), Finset.sum_coe_sort (PhiSet (H := M.e.A)) (fun g => F (M.w u0 j g)),
    sum_PhiSet (Fm.D x (M.pt u0)) M.e (M.he u0)]
  exact Finset.sum_congr rfl (fun τ _ => by rw [M.w_plMap u0 j τ])
end Formalism.MainNotions.Lnk.Mod
