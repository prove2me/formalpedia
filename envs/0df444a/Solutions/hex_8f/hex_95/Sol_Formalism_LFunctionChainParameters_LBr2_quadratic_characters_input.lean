-- Prove2me | solution 1 for Formalism.LFunctionChainParameters.LBr2.quadratic_characters_input
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:33:11.121997+00:00
-- url     : https://prove2.me/submissions/dd8e6646-5e67-4517-b91d-12fccec6c3f4

import Definitions.hex_7e.hex_8e.Def_Formalism_SizeWindowBrackets_SmoothedRemainderRealIntegralFormula
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_37.hex_65.Def_Formalism_LandauZeroFreeBounds_SiegelWalfiszAPOfSiegelLower
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Theorems.hex_f0.hex_a6.Thm_Formalism_LFunctionChainParameters_LBr2_sameChar_prim
import Theorems.hex_28.hex_ed.Thm_Formalism_LFunctionChainParameters_LBr2_twist_primitive
import Theorems.hex_ea.hex_17.Thm_Formalism_LFunctionChainParameters_LBr2_tw_lift
import Theorems.hex_8e.hex_dc.Thm_Formalism_LFunctionChainParameters_LBr2_dirChar_prod
import Theorems.hex_8b.hex_29.Thm_Formalism_LFunctionChainParameters_LBr2_compQ_one
import Theorems.hex_60.hex_61.Thm_Formalism_LFunctionChainParameters_LBr2_compD_one
import Theorems.hex_34.hex_04.Thm_Formalism_LFunctionChainParameters_LBr2_compQ_neg
import Theorems.hex_ff.hex_34.Thm_Formalism_LFunctionChainParameters_LBr2_compD_neg
import Theorems.hex_f9.hex_41.Thm_Formalism_LFunctionChainParameters_LBr2_component_two_one
import Theorems.hex_40.hex_66.Thm_Formalism_LFunctionChainParameters_LBr2_psC_apply
import Theorems.hex_fd.hex_9a.Thm_Formalism_LFunctionChainParameters_LBr2_chC_apply
import Theorems.hex_94.hex_f5.Thm_Formalism_LFunctionChainParameters_LBr2_chpsC_apply
import Theorems.hex_98.hex_0d.Thm_Formalism_LFunctionChainParameters_LBr2_change_level_one
import Theorems.hex_87.hex_d3.Thm_Formalism_LFunctionChainParameters_LHost_HostHyp_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Filter Topology ArithmeticFunction DirichletCharacter
noncomputable section
open Formalism Formalism.LFunctionChainParameters Formalism.LFunctionChainParameters.LBr2
open Formalism Formalism.D5 Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LHost Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
  Formalism.LFunctionChainParameters.LChain2
namespace Formalism.LFunctionChainParameters.LBr2
theorem _root_.solution : HostQuadChars := by
  intro e q d _ _ h
  obtain ⟨hq2, hd2, hqd⟩ := HostHyp_ne h
  have p1 : one1.IsPrimitive := isPrimitive_one_level_one
  have pq := (twist_primitive.2 1 one1 q p1 hq2 (Nat.coprime_one_right q)).1
  have pd := (twist_primitive.2 1 one1 d p1 hd2 (Nat.coprime_one_right d)).1
  have pqd := (twist_primitive.2 (1 * q) (tw one1 q) d pq hd2
    (by rw [one_mul]; exact (Nat.coprime_primes h.2.1 h.1).2 hqd.symm)).1
  have dq : 1 * q ∣ hostN e q d := by rw [one_mul]; exact q_dvd_hostN e q d
  have dd : 1 * d ∣ hostN e q d := by rw [one_mul]; exact d_dvd_hostN e q d
  have dqd : 1 * q * d ∣ hostN e q d := ⟨2 ^ (e + 2), by unfold hostN; ring⟩
  refine ⟨sameChar_prim _ dq _ pq ?_, sameChar_prim _ dd _ pd ?_, sameChar_prim _ dqd _ pqd ?_⟩
  · rw [tw_lift, change_level_one, dirChar_prod psC 1 (changeLevel (q_dvd_hostN e q d) (qc q)) 1
      (component_two_one _ (fun t => by simp [psC_apply])) (compQ_neg _ (by simp [psC_apply]))
      (compD_one _ (by simp [psC_apply])), mul_one]
  · rw [tw_lift, change_level_one, dirChar_prod chC 1 1 (changeLevel (d_dvd_hostN e q d) (qc d))
      (component_two_one _ (fun t => by simp [chC_apply])) (compQ_one _ (by simp [chC_apply]))
      (compD_neg _ (by simp [chC_apply])), mul_one]
  · rw [tw_lift, tw_lift, change_level_one, dirChar_prod chpsC 1 (changeLevel (q_dvd_hostN e q d) (qc q))
      (changeLevel (d_dvd_hostN e q d) (qc d))
      (component_two_one _ (fun t => by simp [chpsC_apply])) (compQ_neg _ (by simp [chpsC_apply]))
      (compD_neg _ (by simp [chpsC_apply]))]
end Formalism.LFunctionChainParameters.LBr2
