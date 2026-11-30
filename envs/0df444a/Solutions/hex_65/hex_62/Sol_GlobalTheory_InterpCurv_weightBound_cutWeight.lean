-- Prove2me | solution 1 for GlobalTheory.InterpCurv.weightBound_cutWeight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:45:06.066686+00:00
-- url     : https://prove2.me/submissions/0f7f4821-5d8e-43b4-a6ac-13174590ceba

import Mathlib
import Definitions.hex_55.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightBoundConst
import Definitions.hex_58.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticFactorMem
import Definitions.hex_42.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivFormulaStatement
import Definitions.hex_ff.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutoffDerivBoundStatement
import Definitions.hex_d4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogisticDerivBoundsStatement
import Definitions.hex_cc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightProfileDerivBoundsStatement
import Definitions.hex_c2.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogRadiusDelNormBoundStatement
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticParameterBoundsOfDensityStatement
import Definitions.hex_7c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMetricGradientFormBound
import Theorems.hex_18.hex_a3.Thm_GlobalTheory_InterpCurv_weightProfile_bounds
import Theorems.hex_c4.hex_f5.Thm_GlobalTheory_HermFrame_OneFormBound_mono
import Theorems.hex_8d.hex_8c.Thm_GlobalTheory_HermFrame_TwoFormBound_mono
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_IsPshC2On_mono
import Theorems.hex_69.hex_69.Thm_GlobalTheory_T_log_radius_del_norm_bound
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_T_quadratic_parameter_bounds_of_density
import Theorems.hex_2c.hex_2c.Thm_GlobalTheory_leviForm_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HermitianInterpolation GlobalTheory.InterpCurv
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.InterpCurv
namespace GlobalTheory.InterpCurv
theorem _root_.solution : ∀ (Cμ CP κ : ℝ) (χ : ℝ → ℝ), 2 * Cμ + 2 < κ → IsCutoff χ →
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] (U : Set (ι → ℂ)) (r : (ι → ℂ) → ℝ)
      (G : (ι → ℂ) → Matrix ι ι ℂ), 0 ≤ Cμ → IsOpen U → ContDiffOn ℝ ∞ r U →
      (∀ z ∈ U, Real.exp 1 ≤ r z) → (∀ z ∈ U, (G z).PosSemidef) →
      (∀ z ∈ U, FormLe (fun ξ η => gradForm r z ξ η / ((r z : ℂ) ^ 2))
        fun ξ η => CP * formOf (G z) ξ η) →
      (∀ z ∈ U, FormAbsLe (ddc (fun x => Real.log (r x)) z) CP (formOf (G z))) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ R : ℝ, 2 ≤ R →
        WeightBound K Cμ U r (fun z => t * cutWeight χ κ R r z) G := by
  intro Cμ CP κ χ hκ hχ
  by_cases hC : 0 ≤ Cμ
  swap
  · exact ⟨0, fun ι _ U r G hC' => absurd hC' hC⟩
  obtain ⟨K₁, hK₁, hb⟩ := weightProfile_bounds hC hκ hχ
  have hA0 : 0 ≤ 2 * Real.pi * |CP| := by positivity
  refine ⟨K₁ * (2 * Real.pi * |CP| + √(2 * Real.pi * |CP|) + 1), ?_⟩
  intro ι _ U r G _ hU hr hre hG hgrad hddc t ht R hR z hz
  beta_reduce
  have hR0 : 0 < R := by linarith
  have hL : 1 / 2 ≤ Real.log R := by
    have := Real.log_le_log (by norm_num) hR
    linarith [Real.log_two_gt_d9]
  have hrz : 0 < r z := (Real.exp_pos 1).trans_le (hre z hz)
  have hr2 : ContDiffAt ℝ 2 r z := (hr.contDiffAt (hU.mem_nhds hz)).of_le (by norm_cast)
  have hu1 : 1 ≤ Real.log (r z) := by
    rw [Real.le_log_iff_exp_le hrz]; exact hre z hz
  have heq : (fun x => t * cutWeight χ κ R r x) =ᶠ[𝓝 z]
      fun x => weightProfile χ κ (Real.log R) t (Real.log (r x)) := by
    filter_upwards [hr2.continuousAt.eventually (lt_mem_nhds hrz)] with x hx
    rw [cutWeight, weightProfile, Real.rpow_def_of_pos (div_pos hx hR0),
      Real.log_div hx.ne' hR0.ne', mul_comm (Real.log (r x) - Real.log R)]
  obtain ⟨hcd, hf0, hf1, hb1, hb2, hb3⟩ := hb t ht (Real.log R) hL (Real.log (r z)) hu1
  have hsz : t * cutWeight χ κ R r z = weightProfile χ κ (Real.log R) t (Real.log (r z)) :=
    heq.self_of_nhds
  have hlog : ContDiffAt ℝ 2 (fun x => Real.log (r x)) z := hr2.log hrz.ne'
  have hρ : r z ^ (-Cμ) = Real.exp (-Cμ * Real.log (r z)) := by
    rw [Real.rpow_def_of_pos hrz, mul_comm]
  rw [hsz, hρ]
  refine ⟨hf0, hf1.le, fun ξ => Or.inr ⟨hf1, ?_⟩⟩
  have hdel : del (fun x => ((t * cutWeight χ κ R r x : ℝ) : ℂ)) z ξ =
      ((deriv (weightProfile χ κ (Real.log R) t) (Real.log (r z)) : ℝ) : ℂ) *
        del (fun x => ((Real.log (r x) : ℝ) : ℂ)) z ξ := by
    rw [del_congr (f := fun x => ((t * cutWeight χ κ R r x : ℝ) : ℂ))
      (g := fun x => ((weightProfile χ κ (Real.log R) t (Real.log (r x)) : ℝ) : ℂ))
      (heq.mono fun x hx => congrArg Complex.ofReal hx)]
    exact del_ofReal_comp (t := fun x => Real.log (r x)) (h := weightProfile χ κ (Real.log R) t)
      (hcd.differentiableAt two_ne_zero).hasDerivAt (hlog.differentiableAt two_ne_zero) ξ
  have hre2 : (leviForm (fun x => t * cutWeight χ κ R r x) z ξ ξ).re =
      deriv (weightProfile χ κ (Real.log R) t) (Real.log (r z)) *
          (leviForm (fun x => Real.log (r x)) z ξ ξ).re +
        deriv (deriv (weightProfile χ κ (Real.log R) t)) (Real.log (r z)) *
          ‖del (fun x => ((Real.log (r x) : ℝ) : ℂ)) z ξ‖ ^ 2 := by
    rw [leviForm_congr heq,
      leviForm_real_comp (h := weightProfile χ κ (Real.log R) t) (t := fun x => Real.log (r x))
        hcd hlog ξ ξ, dbar_ofReal, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      Complex.ofReal_re]
  obtain ⟨ha, hl⟩ := GlobalTheory.T.log_radius_del_norm_bound ι r (G z) CP z hr2 hrz (hG z hz) (hgrad z hz) (hddc z hz) ξ
  obtain ⟨c1, c2, c3, c4⟩ := GlobalTheory.T.quadratic_parameter_bounds_of_density K₁ (2 * Real.pi * |CP|) (gnorm (G z) ξ)
    (weightProfile χ κ (Real.log R) t (Real.log (r z)))
    (deriv (weightProfile χ κ (Real.log R) t) (Real.log (r z)))
    (deriv (deriv (weightProfile χ κ (Real.log R) t)) (Real.log (r z)))
    (Real.exp (-Cμ * Real.log (r z))) ‖del (fun x => ((Real.log (r x) : ℝ) : ℂ)) z ξ‖
    (leviForm (fun x => Real.log (r x)) z ξ ξ).re hK₁ hA0 (gnorm_nonneg _ _) hf0 hf1
    (Real.exp_pos _).le (norm_nonneg _) ha hl hb1 hb2 hb3
  rw [hdel, hre2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact ⟨c1, c2, c3, c4⟩
end GlobalTheory.InterpCurv
