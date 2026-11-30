-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.assembly_numerics_of_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:44:26.043522+00:00
-- url     : https://prove2.me/submissions/194c3e8e-f211-495e-9bd1-155757f583d1

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
import Theorems.hex_42.hex_ff.Thm_Formalism_MainNotions_BridgeLemma_one_le_typed_factor
import Theorems.hex_8f.hex_6e.Thm_Formalism_MainNotions_BridgeLemma_off_diagonal_numerics
import Theorems.hex_42.hex_c4.Thm_Formalism_MainNotions_BridgeLemma_diagonal_numerics
import Theorems.hex_6c.hex_74.Thm_Formalism_MainNotions_BridgeLemma_basic_scale_inequalities
import Theorems.hex_76.hex_66.Thm_Formalism_MainNotions_BridgeLemma_two_pow_neg_le_exp_neg_half
import Theorems.hex_41.hex_22.Thm_Formalism_MainNotions_BridgeLemma_loop_factor_le_exp
import Theorems.hex_4e.hex_5b.Thm_Formalism_MainNotions_BridgeLemma_nongeneric_factor_le
import Theorems.hex_45.hex_a2.Thm_Formalism_MainNotions_BridgeLemma_error_term_le_exp_neg
import Theorems.hex_87.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_prod_local_factors_le
import Theorems.hex_c2.hex_73.Thm_Formalism_MainNotions_BridgeLemma_separation_numerics
import Theorems.hex_df.hex_3f.Thm_Formalism_MainNotions_BridgeLemma_base_rpow_eq_exp
import Theorems.hex_30.hex_ea.Thm_Formalism_MainNotions_BridgeLemma_error_sum_le
import Theorems.hex_99.hex_76.Thm_Formalism_MainNotions_BridgeLemma_typed_factor_split_of_data
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_77.hex_50.Thm_Formalism_MainNotions_sc_one_lt_L
import Theorems.hex_e6.hex_6a.Thm_Formalism_MainNotions_two_le_fR
import Theorems.hex_1f.hex_da.Thm_Formalism_MainNotions_two_le_mR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (large₂ : SizeData₂ D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (C0 C' Cl Cg cb Cu cT CT : ℝ) (ca : AdmissibleBoundsFromSource.AdmC) (hOk : ca.Ok Cg) (hCl : 2 < Cl)
    (hG : AdmissibleBoundsFromSource.GamDef D large₂ ca.CE ca.CN) (hH : AdmissibleBoundsFromSource.hyp D large₂ C0 C' Cl Cg cb Cu cT CT)
    (hk1 : 2 * (1030 * ca.CA + 3) ≤ (D.R.k : ℝ)) (hk2 : 3000 ≤ (D.R.k : ℝ)) (hk3 : ca.CA' ≤ (D.R.k : ℝ) ^ ca.c5)
    (hk4 : 1 ≤ ca.cL * Real.log D.R.k) (hk5 : 1 ≤ ca.cN * Real.log D.R.k)
    (hb : 13 + 8 * ca.CA + 8 * ca.Ce ≤ large₂.sc.b) : AdmissibleConstantInequalities D large₂ ca := by
  obtain ⟨-, -, -, -, -, -, o7, o8, -, o10, -⟩ := hOk
  have hF3 : HostFactorProductPowerIdentity D := typed_factor_split_of_data D hH.1
  obtain ⟨a1, a2, a3, a4, -, -, -, -, -, -, -, a12, -, a14, -, -, -, -, -, a20, -⟩ := hH.2.1
  have hm2 := two_le_mR D
  have hf2 := two_le_fR D
  have hL1 := sc_one_lt_L large₂
  have hrm : 2 * (D.R.rS : ℝ) + 2 = (D.R.m : ℝ) := by exact_mod_cast two_rS_add_two D
  have hfk : (D.R.f : ℝ) ≤ (D.R.k : ℝ) := by exact_mod_cast a4
  have hm4f : (D.R.m : ℝ) ^ 4 ≤ (D.R.f : ℝ) := by exact_mod_cast a3
  have hmaxE : ca.CE ≤ max ca.CE ca.CN := le_max_left _ _
  have hmaxN : ca.CN ≤ max ca.CE ca.CN := le_max_right _ _
  unfold AdmissibleBoundsFromSource.GamDef at hG
  obtain ⟨b1, b2, b3, b4⟩ := basic_scale_inequalities (D.R.k : ℝ) (D.R.m : ℝ) (D.R.f : ℝ) large₂.sc.L C' large₂.CGam ca.CN hm2 hf2 hL1 a1 a2
    (by linarith) (by linarith)
  have hkL : 512 * large₂.sc.L ≤ (D.R.k : ℝ) := by linarith
  have hbexp : large₂.sc.b = Real.exp large₂.sc.L := rfl
  have e2 := two_pow_neg_le_exp_neg_half (D.R.k : ℝ) (D.R.m : ℝ) (D.R.rS : ℝ) (by linarith) (by linarith) hrm
  have hδ0 : 0 < Real.exp (-(7 * large₂.sc.L)) := Real.exp_pos _
  have hδ1 : Real.exp (-(7 * large₂.sc.L)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hA : nongenericFactor D large₂ ca.cN ca.CN ≤ Real.exp (-(7 * large₂.sc.L)) ^ 3 :=
    nongeneric_factor_le _ _ _ _ _ _ _ _ hbexp (by linarith) hkL hf2 hL1 hk5 e2 b3
  have hA1 : nongenericFactor D large₂ ca.cN ca.CN ≤ 1 := le_trans hA (pow_le_one₀ hδ0.le hδ1)
  have hE : loopFactor D ca.cL ≤ Real.exp (-(7 * large₂.sc.L)) :=
    le_trans (loop_factor_le_exp _ _ _ _ hkL hf2 hL1 hk4) (Real.exp_le_exp.2 (by linarith))
  have hE0 : 0 ≤ loopFactor D ca.cL := (Real.exp_pos _).le
  have he : eSum D ca.Ce ≤ Real.exp (-(7 * large₂.sc.L)) :=
    le_trans (error_sum_le D ca.Ce o10 (by linarith))
      (error_term_le_exp_neg _ _ _ _ _ _ hbexp o10 (by linarith) hkL hfk hf2 hL1 e2)
  have hf3 : f3 D ≤ 1 + Real.exp (-(7 * large₂.sc.L)) := by
    have y0 : f3 D = (∏ i : Fin 2, (1 + 3 / (D.host.g i : ℝ))) ^ D.R.f := hF3
    rw [y0, Fin.prod_univ_two]
    exact prod_local_factors_le _ _ _ _ _ _ hbexp (by linarith) (by linarith) hfk a12 a14
  have hf30 : 0 ≤ f3 D := le_trans zero_le_one (one_le_typed_factor D)
  obtain ⟨c1, c2⟩ := separation_numerics (D.R.k : ℝ) (D.R.m : ℝ) (D.R.f : ℝ) large₂.sc.L (D.R.rS : ℝ) (NA D) Cl (D.s.Del : ℝ) ca.CA
    hm2 hf2 hL1 hCl o8 hm4f hrm rfl a20 hk1 hk2
  refine ⟨c1, c2, hk3, ⟨Real.exp (-(7 * large₂.sc.L)), hδ0, ?_⟩, ⟨1, one_pos, ?_⟩⟩
  · have hb7 : large₂.sc.b ^ (-7 : ℝ) = Real.exp (-(7 * large₂.sc.L)) := by rw [base_rpow_eq_exp]; congr 1; ring
    rw [hb7]
    refine off_diagonal_numerics _ _ _ _ _ ca.CA _ hδ0 hδ1 hf30 hf3 hE0 hE he hA o8.le ?_
    unfold AdmissibleBoundsFromSource.eta0
    rw [base_rpow_eq_exp]
    have : Real.exp (-(6 : ℝ) * large₂.sc.L) = large₂.sc.b * Real.exp (-(7 * large₂.sc.L)) := by
      rw [hbexp, ← Real.exp_add]; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hδ0.le
  · refine diagonal_numerics _ _ _ _ _ (by linarith) hE0 (le_trans hE hδ1) ?_ hA1 ?_
    · exact Real.one_le_exp (by positivity)
    · have hGam : AdmissibleBoundsFromSource.Gam D = Real.exp (large₂.CGam * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) := by
        unfold AdmissibleBoundsFromSource.Gam
        rw [← large₂.Gam_eq D.u₀, Real.exp_log (lt_trans one_pos (D.mem D.u₀).A.one_lt_gammaP)]
      rw [hGam]
      have hM0 : 0 ≤ (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L := by linarith
      have w1 : Real.exp (ca.CE * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) *
          Real.exp ((D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) ≤
          Real.exp (large₂.CGam * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have : (ca.CE + 1) * ((D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) ≤
            large₂.CGam * ((D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) :=
          mul_le_mul_of_nonneg_right (by linarith) hM0
        calc _ = (ca.CE + 1) * ((D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) := by ring
          _ ≤ large₂.CGam * ((D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) := this
          _ = _ := by ring
      have w2 : (10 : ℝ) ≤ Real.exp ((D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) := by
        have := Real.add_one_le_exp ((D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L)
        linarith
      have w3 : 0 < Real.exp (ca.CE * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) := Real.exp_pos _
      have w4 : Real.exp (ca.CE * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) * 10 ≤
          Real.exp (ca.CE * (D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) *
          Real.exp ((D.R.m : ℝ) ^ 5 * (D.R.f : ℝ) * large₂.sc.L) := mul_le_mul_of_nonneg_left w2 w3.le
      linarith
end Formalism.MainNotions.BridgeLemma
