-- Prove2me | solution 1 for GlobalTheory.Chamber.integrable_gamma_and_integral_exp_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:41:37.078651+00:00
-- url     : https://prove2.me/submissions/b7e11747-c3bb-4add-93b7-deb61ef8eb07

import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_55.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormulaStatement
import Definitions.hex_06.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaFunctionBoundedSupportStatement
import Definitions.hex_dc.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaIntegralAlternatingSum
import Theorems.hex_96.hex_8f.Thm_GlobalTheory_Chamber_norm_eLC
import Theorems.hex_69.hex_8b.Thm_GlobalTheory_Chamber_tendsto_eLC_smul
import Theorems.hex_df.hex_90.Thm_GlobalTheory_Chamber_tendsto_epsOfC_smul
import Theorems.hex_db.hex_0e.Thm_GlobalTheory_Chamber_IsGMFam_mul
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_ab.hex_e7.Thm_GlobalTheory_T_exponential_gamma_integral_formula
import Theorems.hex_ab.hex_c5.Thm_GlobalTheory_T_gamma_function_bounded_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.Chamber
namespace GlobalTheory.Chamber
theorem _root_.solution (k : ℕ) (P R : Finset (SV k)) (Y : A0 k) (hP : IsPar P) (hR : R ⊆ P) :
    Integrable (fun H : aMQ (aP P) R => gamP P R Y H) ∧ ∀ l ∈ generic k,
      ∫ H : aMQ (aP P) R, eL l H * gamP P R Y H =
        ∑ S ∈ between P R, (-1) ^ (P \ S).card * epsHat P S l * eps S R l * eL l (pr S Y - pr R Y) := by
  obtain ⟨C, hC⟩ := GlobalTheory.T.gamma_function_bounded_support k P R Y hP hR
  obtain ⟨m, hm⟩ := GlobalTheory.T.exponential_gamma_integral_formula k P R Y hP hR
  have hb : ∀ (t : ℝ) (H : aMQ (aP P) R), |t| ≤ 1 → gamP P R Y H ≠ 0 →
      Real.exp (-⟪t • m, (H : A0 k)⟫_ℝ) ≤ Real.exp (‖m‖ * C) := fun t H ht h => by
    refine Real.exp_le_exp.2 ((neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_))
    refine mul_le_mul ?_ (hC H H.2 h) (norm_nonneg _) (norm_nonneg _)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ht
  have hint : Integrable (fun H : aMQ (aP P) R => (gamP P R Y H : ℂ)) := by
    have h1 := (hm 1 one_pos 0).1
    have e : (fun H : aMQ (aP P) R => (gamP P R Y H : ℂ)) =
        fun H : aMQ (aP P) R => eLC 0 ((-1 : ℝ) • m) H * (eLC 0 ((1 : ℝ) • m) H * gamP P R Y H) := by
      funext H
      rw [← mul_assoc, eLC, eLC, ← Complex.exp_add]
      simp
    have hc : Continuous fun H : aMQ (aP P) R => eLC 0 ((-1 : ℝ) • m) H := by unfold eLC; fun_prop
    rw [e]
    refine (h1.norm.const_mul (Real.exp (‖m‖ * C))).mono' (hc.aestronglyMeasurable.mul h1.1)
      (Eventually.of_forall fun H => ?_)
    by_cases h : gamP P R Y H = 0
    · simp [h]
    · rw [norm_mul, norm_eLC]
      exact mul_le_mul_of_nonneg_right (hb _ H (by simp) h) (norm_nonneg _)
  refine ⟨by simpa using hint.re, fun l hl => ?_⟩
  have hL : Tendsto (fun t : ℝ => ∫ H : aMQ (aP P) R, eLC l (t • m) H * gamP P R Y H) (𝓝[>] 0)
      (𝓝 (∫ H : aMQ (aP P) R, eL l H * gamP P R Y H)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun H => Real.exp (‖m‖ * C) * ‖(gamP P R Y H : ℂ)‖) ?_ ?_ (hint.norm.const_mul _)
      (Eventually.of_forall fun H => ((tendsto_eLC_smul l m H).mono_left nhdsWithin_le_nhds).mul_const _)
    · filter_upwards [self_mem_nhdsWithin] with t ht using (hm t ht l).1.1
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht
      refine Eventually.of_forall fun H => ?_
      by_cases h : gamP P R Y H = 0
      · simp [h]
      · rw [norm_mul, norm_eLC]
        exact mul_le_mul_of_nonneg_right (hb _ H (by rw [abs_of_pos ht.1]; exact ht.2.le) h) (norm_nonneg _)
  have hRt : Tendsto (fun t : ℝ => ∑ S ∈ between P R, (-1) ^ (P \ S).card * epsOfC (P \ S) (wt S) l (t • m) *
      epsOfC (S \ R) (rt S) l (t • m) * eLC l (t • m) (pr S Y - pr R Y)) (𝓝 0)
      (𝓝 (∑ S ∈ between P R, (-1) ^ (P \ S).card * epsHat P S l * eps S R l * eL l (pr S Y - pr R Y))) := by
    refine tendsto_finsetSum _ fun S hS => ?_
    have hSP : S ⊆ P := mem_powerset.1 (mem_filter.1 hS).1
    refine (((tendsto_epsOfC_smul _ _ l m (hl P hP S hSP)).const_mul _).mul
      (tendsto_epsOfC_smul _ _ l m fun u hu => ?_)).mul (tendsto_eLC_smul l m _)
    exact hl S (hP.mono hSP) (S.erase u) (erase_subset _ _) u
      (mem_sdiff.2 ⟨(mem_sdiff.1 hu).1, notMem_erase _ _⟩)
  refine tendsto_nhds_unique hL ((hRt.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht using (hm t ht l).2.symm
end GlobalTheory.Chamber
