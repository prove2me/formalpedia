-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualGlobalQueryRuntime.correction_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T18:44:58.877427+00:00
-- url     : https://prove2.me/submissions/d0873744-48cf-4a78-8a6e-9de07b42e38f

import Definitions.hex_30.hex_b8.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_GlobalBank
import Definitions.hex_11.hex_0e.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryActualColoredRuntime
import Definitions.hex_c9.hex_94.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryUniformQueryTime
import Definitions.hex_82.hex_f3.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Global_TernaryActualGlobalQueryRuntime
import Theorems.hex_35.hex_4a.Thm_WeightedCache3SUMRefinement_e1ae71d_ThreeSum_WeightedGlobalActualSeedRuntime_menu_square_bound


set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
noncomputable section
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualGlobalQueryRuntime
open Light Real Filter StageBounds
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalNativeCompleteFrontend
open WeightedGlobalActualPrefixRuntime WeightedGlobalActualSeedRuntime WeightedGlobalActualColoredRuntime
open WeightedGlobalOversizePrime WeightedGlobalOversizeRates WeightedGlobalOversizeOverhead WeightedGlobalCoverScale WeightedGlobalEntropyRates
open scoped Topology BigOperators
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
attribute [local instance] Classical.propDecidable
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualGlobalQueryRuntime
theorem _root_.solution {K k m F n Hdet : ℕ} (S : State K m)
    (hJ : radixLength m n≤S.arena.J) :
    totalCorrection k F Hdet S n≤
      (16*menuCoefficient K (nativePrime K m)+(TernaryMomentSchedule.channels (2*Hdet+1)).length)*
        (S.arena.J+1)^7*(wantedCap K k m F n S.arena.J*queryCap S n):=by
  have hmenu:=menu_square_bound K m S.arena.J
  have hcoord : (S.arena.J+2)^4≤16*(S.arena.J+1)^4:=by nlinarith only [Nat.pow_le_pow_left (show S.arena.J+2≤2*(S.arena.J+1) by omega) 4]
  have hmult:=Nat.mul_le_mul (Nat.mul_le_mul hJ hmenu) hcoord
  have hmain : radixLength m n*(menuSize K m S.arena.J*menuSize K m S.arena.J+1)*(S.arena.J+2)^4≤
      16*menuCoefficient K (nativePrime K m)*(S.arena.J+1)^7:=by
    have hh : S.arena.J≤S.arena.J+1:=by omega
    have hh':=Nat.mul_le_mul_right (menuCoefficient K (nativePrime K m)*(S.arena.J+1)^2*(16*(S.arena.J+1)^4)) hh
    nlinarith only [hmult,hh']
  have hm:=Nat.mul_le_mul_right (wantedCap K k m F n S.arena.J*queryCap S n) hmain
  have hpow : 1≤(S.arena.J+1)^7:=Nat.one_le_pow _ _ (by omega)
  have ha:=Nat.mul_le_mul_right
    ((TernaryMomentSchedule.channels (2*Hdet+1)).length*(wantedCap K k m F n S.arena.J*queryCap S n)) hpow
  unfold totalCorrection prefixCorrection
  nlinarith only [hm,ha]
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedGlobalActualGlobalQueryRuntime
