-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.Br.log_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:57:28.901667+00:00
-- url     : https://prove2.me/submissions/9e1ea38c-6e39-42b2-a445-42f83474557c

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_2c.hex_ca.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_floor_div_le
import Theorems.hex_5d.hex_96.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_lip_triv
import Theorems.hex_5d.hex_49.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_sum_vM_le
import Theorems.hex_dc.hex_7f.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_truncC
import Theorems.hex_14.hex_39.Thm_Formalism_LFunctionChainParameters_ThickSetMeanBounds_AN_truncR
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes Formalism.MainNotions.ShortIntervalPrimes.Br
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Formalism.HermitianLattices.GL2PrimeSums (psum psumR Gchi Gone)
open Formalism.LFunctionChainParameters.ThickSetMeanBounds.AN (truncC truncR sum_vM_le floor_div_le lip_triv)
namespace Formalism.MainNotions.ShortIntervalPrimes.Br
theorem _root_.solution {E : Type*} [NormedAddCommGroup E] (F : ℝ → E) (A : ℝ) (hA : 0 < A)
    (h : ∀ w w' : ℝ, 0 < w → 0 < w' → ‖F w - F w'‖ ≤ 3 * A / min w w' * |w - w'|)
    (w1 w2 : ℝ) (h1 : 0 < w1) (h12 : w1 ≤ w2) : ‖F w2 - F w1‖ ≤ 3 * A * Real.log (w2 / w1) := by
  set L : ℝ := Real.log (w2 / w1) with hL
  have h2 : 0 < w2 := lt_of_lt_of_le h1 h12
  have hL0 : 0 ≤ L := Real.log_nonneg ((one_le_div h1).2 h12)
  have step : ∀ k : ℕ, 1 ≤ k → L ≤ k → ‖F w2 - F w1‖ ≤ 3 * A * (L + L ^ 2 / k) := by
    intro k hk hLk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    set t : ℕ → ℝ := fun i => w1 * Real.exp (L / k * i) with ht
    have ht0 : t 0 = w1 := by simp [ht]
    have htk : t k = w2 := by
      simp only [ht]
      rw [div_mul_cancel₀ _ hk0.ne', hL, Real.exp_log (div_pos h2 h1)]
      field_simp
    have htel : F w2 - F w1 = ∑ i ∈ range k, (F (t (i + 1)) - F (t i)) := by
      rw [Finset.sum_range_sub (fun i => F (t i)), ht0, htk]
    have hx0 : 0 ≤ L / k := by positivity
    have hx1 : L / k ≤ 1 := (div_le_one hk0).2 hLk
    have hexp : Real.exp (L / k) - 1 ≤ L / k + (L / k) ^ 2 := by
      have := Real.abs_exp_sub_one_sub_id_le (x := L / k) (by rw [abs_of_nonneg hx0]; exact hx1)
      have := (abs_le.1 this).2
      linarith
    have hterm : ∀ i ∈ range k, ‖F (t (i + 1)) - F (t i)‖ ≤ 3 * A * (L / k + (L / k) ^ 2) := by
      intro i _
      have hti : 0 < t i := by simp only [ht]; positivity
      have hti1 : t (i + 1) = t i * Real.exp (L / k) := by
        simp only [ht]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        push_cast; ring
      have hge : t i ≤ t (i + 1) := by
        rw [hti1]
        have : 1 ≤ Real.exp (L / k) := Real.one_le_exp hx0
        nlinarith
      have hb := h (t (i + 1)) (t i) (lt_of_lt_of_le hti hge) hti
      rw [min_eq_right hge, abs_of_nonneg (by linarith)] at hb
      refine hb.trans ?_
      have e : 3 * A / t i * (t (i + 1) - t i) = 3 * A * (Real.exp (L / k) - 1) := by
        rw [hti1]; field_simp
      rw [e]
      exact mul_le_mul_of_nonneg_left hexp (by positivity)
    rw [htel]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
    apply le_of_eq
    field_simp
  have hlim : Tendsto (fun k : ℕ => 3 * A * (L + L ^ 2 / (k : ℝ))) atTop (𝓝 (3 * A * (L + 0))) :=
    (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (L ^ 2))).const_mul _
  rw [add_zero] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈L⌉₊] with k hk1 hk2
  exact step k hk1 ((Nat.le_ceil L).trans (by exact_mod_cast hk2))
end Formalism.MainNotions.ShortIntervalPrimes.Br
