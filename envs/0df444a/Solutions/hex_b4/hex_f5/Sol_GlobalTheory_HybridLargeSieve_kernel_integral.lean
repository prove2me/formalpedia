-- Prove2me | solution 1 for GlobalTheory.HybridLargeSieve.kernel_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:18:56.359343+00:00
-- url     : https://prove2.me/submissions/8fa0ac0a-9b0f-4473-b436-a1816e7914bb

import Mathlib
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralNormSqLp
import Definitions.hex_23.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultiplicativeLargeSieveStatement
import Definitions.hex_35.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HybridLargeSieve
import Theorems.hex_24.hex_04.Thm_GlobalTheory_HybridLargeSieve_kernel_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.HybridLargeSieve
namespace GlobalTheory.HybridLargeSieve
theorem _root_.solution (n δ : ℝ) (hn : 0 < n) (hδ : 0 ≤ δ) :
    IntegrableOn (fun x : ℝ => if x < n ∧ n ≤ x * Real.exp δ then 1 / x else 0) (Set.Ioi 0) ∧
    ∫ x in Set.Ioi (0 : ℝ), (if x < n ∧ n ≤ x * Real.exp δ then 1 / x else 0) = δ := by
  have he := Real.exp_pos δ
  have ha : 0 < n / Real.exp δ := div_pos hn he
  have hfun : (fun x : ℝ => if x < n ∧ n ≤ x * Real.exp δ then 1 / x else 0) =
      (Set.Ico (n / Real.exp δ) n).indicator (fun x => 1 / x) := funext (kernel_eq n δ)
  have hcont : ContinuousOn (fun x : ℝ => 1 / x) (Set.Icc (n / Real.exp δ) n) :=
    continuousOn_const.div continuousOn_id (fun x hx => (ha.trans_le hx.1).ne')
  have hI : IntegrableOn (fun x : ℝ => 1 / x) (Set.Ico (n / Real.exp δ) n) :=
    hcont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hsub : Set.Ico (n / Real.exp δ) n ⊆ Set.Ioi 0 := fun x hx => ha.trans_le hx.1
  rw [hfun]
  refine ⟨((integrable_indicator_iff measurableSet_Ico).2 hI).integrableOn, ?_⟩
  rw [setIntegral_indicator measurableSet_Ico, Set.inter_eq_right.2 hsub,
    integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (div_le_self hn.le (Real.one_le_exp hδ)),
    integral_one_div_of_pos ha hn, div_div_cancel₀ hn.ne', Real.log_exp]
end GlobalTheory.HybridLargeSieve
