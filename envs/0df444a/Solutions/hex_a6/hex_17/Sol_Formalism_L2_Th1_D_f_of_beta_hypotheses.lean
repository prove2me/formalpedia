-- Prove2me | solution 1 for Formalism.L2.Th1.D.f_of_beta_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:12:47.401448+00:00
-- url     : https://prove2.me/submissions/cd17ed36-e7d0-401a-9116-c765197b491b

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_18.hex_b7.Def_Formalism_ThetaLogCoordinates_UniformThetaSubstitution_FinalS
import Definitions.hex_c6.hex_29.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_IntegralPartAtVariable
import Theorems.hex_29.hex_80.Thm_Formalism_L2_Th1_D_SubstitutionCoefficientLemmas_left_eq
import Theorems.hex_55.hex_bc.Thm_Formalism_L2_Th1_D_SubstitutionCoefficientLemmas_right_eq
import Theorems.hex_4f.hex_69.Thm_Formalism_L2_Th1_D_SubstitutionCoefficientLemmas_approx
import Theorems.hex_05.hex_45.Thm_Formalism_L2_Th1_D_SubstitutionCoefficientLemmas_coeff_diff
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_62.hex_a9.Thm_Formalism_FG_InjVAux_HasOrd_sub
import Theorems.hex_d8.hex_a1.Thm_Formalism_L2_Th1_D_B4_simeq_sub_zero
import Theorems.hex_e4.hex_2d.Thm_Formalism_L2_Th1_D_Pair_cc_lgF
import Theorems.hex_f1.hex_ce.Thm_Formalism_L2_Th1_D_Pair_constantCoeff_inVar_eq_zero
import Theorems.hex_21.hex_7e.Thm_Formalism_L2_Th1_D_sigma_isometry
import Theorems.hex_72.hex_41.Thm_Formalism_L2_Th1_D_simeq_closed
import Theorems.hex_56.hex_2d.Thm_Formalism_LT_CoeffP_Bd_pow
import Theorems.hex_e9.hex_ce.Thm_Formalism_LT_InvIntP_Low_sub
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_b8.hex_3d.Thm_Formalism_LT_LTL_Cong_pow
import Theorems.hex_11.hex_66.Thm_Formalism_LT_LTL_Near_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 UnrOK IsLawOfLog BetaHyp frobVar)
open MvPowerSeries
open SubstitutionCoefficientLemmas Pair
namespace Formalism.L2.Th1.D
theorem _root_.solution : FOfBetaHyp := by
  intro K _ _ _ l σ hU hζ F hF be0 hB
  obtain ⟨ζ0, hζ0⟩ := hζ
  refine ⟨⟨hB.1, hB.2.1, hB.2.2.1⟩, ?_⟩
  intro α hα hfix e e' he he'
  have hp := hU.1
  have hl : 2 ≤ l := hp.two_le
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hp.one_lt
  have hiso := sigma_isometry K l σ hU
  have hcont : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hiso).continuous
  choose a haS han using fun k => approx hU hF hB hζ0 k α hα hfix
  have hlim : Filter.Tendsto a Filter.atTop (nhds α) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_)
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hl1))
    rw [norm_sub_rev]
    exact han k
  have hlimσ : Filter.Tendsto (fun k => σ (a k)) Filter.atTop (nhds (σ α)) :=
    (hcont.tendsto α).comp hlim
  have hG0 : constantCoeff (at1 (0 : Fin 2) (lgF K l)) = 0 := constantCoeff_inVar_eq_zero _ (cc_lgF hl)
  have hH0 : constantCoeff (at1 (1 : Fin 2) (lgF K l)) = 0 := constantCoeff_inVar_eq_zero _ (cc_lgF hl)
  have key := simeq_closed K l σ hU (Fin 2)
    (fun k => subst ![C (a k) * at1 (0 : Fin 2) (lgF K l), at1 (1 : Fin 2) (lgF K l)] (addC l be0) -
      subst ![at1 (0 : Fin 2) (lgF K l), C (σ (a k)) * at1 (1 : Fin 2) (lgF K l)] (addC l be0))
    (subst ![C α * at1 (0 : Fin 2) (lgF K l), at1 (1 : Fin 2) (lgF K l)] (addC l be0) -
      subst ![at1 (0 : Fin 2) (lgF K l), C (σ α) * at1 (1 : Fin 2) (lgF K l)] (addC l be0))
    (by
      intro n
      obtain ⟨T, c, hT⟩ := coeff_diff hG0 hH0 (addC l be0) n
      simp only [hT]
      refine Filter.Tendsto.sub ?_ ?_
      · exact tendsto_finsetSum _ fun d _ => (hlim.pow _).mul_const _
      · exact tendsto_finsetSum _ fun d _ => (hlimσ.pow _).mul_const _)
    (fun k => B4.simeq_sub_zero (haS k).2.2)
  rw [← left_eq hl he, ← right_eq hl he']
  unfold Simeq at key ⊢
  rwa [sub_zero] at key
end Formalism.L2.Th1.D
