-- Prove2me | solution 1 for Formalism.L2.Th1.Top.JetsCM_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:31:23.064051+00:00
-- url     : https://prove2.me/submissions/59cfad1e-e578-4295-b511-3ebc206bfb47

import Definitions.hex_1f.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_GoodModelAll
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Theorems.hex_d1.hex_c2.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_two
import Theorems.hex_f9.hex_13.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_four_normInt
import Theorems.hex_5e.hex_36.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_sum_bar
import Theorems.hex_f5.hex_c6.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_diff_sq
import Theorems.hex_65.hex_19.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_norm_al
import Theorems.hex_3f.hex_64.Thm_Formalism_L2_Th1_Top_OrthogonalGaussModelNormLemmas_coeffIn
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_7d.hex_a4.Thm_Formalism_InvariantFactorPaths_G7_StarEntryOperators_norm_nat
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_0e.hex_7c.Thm_Formalism_L2_Th1_A_shortInv
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_60.hex_30.Thm_Formalism_L2_Th1_D_BrC_norm_two
import Theorems.hex_13.hex_f0.Thm_Formalism_L2_Th1_D_EAux_norm_two
import Theorems.hex_8a.hex_d3.Thm_Formalism_L2_Th1_D_OrbitCoverLemmas_norm_two
import Theorems.hex_ad.hex_82.Thm_Formalism_L2_Th1_E_ScaledModelNorms_norm_nat
import Theorems.hex_fa.hex_96.Thm_Formalism_L2_Th1_E_ScaledModelNorms_norm_two
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_11.hex_db.Thm_Formalism_L2_Th1_G_curveJetsUnramThm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg shortW)
open Formalism.L2.Th1.D (normInt)
open Formalism.G (unitBall)
namespace Formalism.L2.Th1.Top
theorem _root_.solution (hD : CMDatum) : JetsCM := by
  intro dK L hmod hCM p _ hp2 hpd ι hW
  obtain ⟨m, hm⟩ : ∃ m : ℤ, (p : ℤ) = 2 * m + 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · exact absurd h hp2
    · exact ⟨(p : ℤ) / 2, by omega⟩
  have hN : ¬ (p : ℤ) ∣ normInt dK m 1 := by
    intro h
    have h4 := OrthogonalGaussModelNormLemmas.four_normInt hmod m
    apply hpd
    have h2 : (p : ℤ) ∣ (dK : ℤ) := by
      have e : (dK : ℤ) = 4 * normInt dK m 1 - (p : ℤ) * (p : ℤ) := by
        rw [h4, hm]
        ring
      rw [e]
      exact dvd_sub (Dvd.dvd.mul_left h 4) (Dvd.intro _ rfl)
    exact_mod_cast h2
  obtain ⟨S, neg, xP, yP, hE, hx, hy, hprod, hs⟩ := hD dK L hmod hCM p ι hW m 1 hN
  have hb2 : (curveL p L ι).b₂ = 0 := (Formalism.L2.Th1.A.shortInv ℂ_[p] _ _).1
  have hdiff : ‖ι ((m : ℂ) + ((1 : ℤ) : ℂ) * omegaK dK) -
      ι ((m : ℂ) + ((1 : ℤ) : ℂ) * (1 - omegaK dK))‖ = 1 := by
    have h1 := congrArg norm (OrthogonalGaussModelNormLemmas.diff_sq ι dK m)
    rw [norm_pow, norm_neg, Formalism.L2.Th1.E.ScaledModelNorms.norm_nat p hpd] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  exact Formalism.L2.Th1.G.curveJetsUnramThm ℂ_[p] (curveL p L ι) (OrthogonalGaussModelNormLemmas.coeffIn hW)
    (OrthogonalGaussModelNormLemmas.norm_two p hp2) (ι (Formalism.L2.Th1.F.s2 L)) _ _ (2 * m + 1) S neg xP yP hE hx hy hprod
    (OrthogonalGaussModelNormLemmas.norm_al ι hmod m hN) (OrthogonalGaussModelNormLemmas.sum_bar ι dK m) hdiff (by rw [hb2]; simp) hs
end Formalism.L2.Th1.Top
