-- Prove2me | solution 1 for GlobalTheory.KZ.AutoPin.compPow_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T17:35:26.3445+00:00
-- url     : https://prove2.me/submissions/7c1170ca-6d2f-40e9-9e50-b4e642b1fd7b

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_b7.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoefficientCongruenceOfTwistedValues
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SeriesEqZeroOfValsTendstoZero
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Definitions.hex_b3.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowerSeriesEqOfCongruentValuesAtPrimitiveRoots
import Theorems.hex_65.hex_02.Thm_GlobalTheory_KZ_AutoPin_polyPow_coeff_self
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_44.hex_24.Thm_GlobalTheory_CoverGlue_mem_range
import Theorems.hex_02.hex_ac.Thm_GlobalTheory_Cut_ShaBound_LocTriv_mem_range
import Theorems.hex_35.hex_c7.Thm_GlobalTheory_EmbThroughCompletion_sum_eq_zero
import Theorems.hex_7e.hex_64.Thm_GlobalTheory_EmbUnitBallConj_sum_eq_zero
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_68.hex_d2.Thm_GlobalTheory_IntegralCombination_sum_eq_zero
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_d1.hex_24.Thm_GlobalTheory_Published_PoitouTate_NineTermExact_sum_eq_zero
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_fd.hex_68.Thm_GlobalTheory_UU_TwistNonvan_sum_eq_zero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin
namespace GlobalTheory.KZ.AutoPin
theorem _root_.solution {l : ℕ} [Fact l.Prime] (B : PowerSeries (Qbar l)) (j : ℕ) (hB : ∀ i < j, B.coeff i = 0) :
    (∀ n < j, (compPow l B).coeff n = 0) ∧ (compPow l B).coeff j = (l : Qbar l) ^ j * B.coeff j := by
  refine ⟨fun n hn => ?_, ?_⟩
  · rw [compPow, PowerSeries.coeff_mk]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [hB k (by have := Finset.mem_range.1 hk; omega), zero_mul]
  · rw [compPow, PowerSeries.coeff_mk, Finset.sum_range_succ, polyPow_coeff_self, Finset.sum_eq_zero, zero_add, mul_comm]
    intro k hk
    rw [hB k (Finset.mem_range.1 hk), zero_mul]
end GlobalTheory.KZ.AutoPin
