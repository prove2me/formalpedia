-- Prove2me | solution 1 for GlobalTheory.HasLogGrowth.tendsto_prod_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:31:07.174197+00:00
-- url     : https://prove2.me/submissions/95def364-3004-4bbd-8d0f-b46fb9efec62

import Mathlib
import Definitions.hex_47.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_SmulOneLeAndLeSmulOneIffEigenvalues
import Definitions.hex_b2.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NeZeroOnHyperplaneOfEventuallyNeZero
import Definitions.hex_d4.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ContinuousNormMulOneAddAbsLogPow
import Theorems.hex_ad.hex_31.Thm_GlobalTheory_continuous_norm_mul_one_add_abs_log_pow
import Theorems.hex_e7.hex_91.Thm_GlobalTheory_logWeight_le_prod
import Theorems.hex_0d.hex_d7.Thm_GlobalTheory_HasLogGrowth_comp
import Theorems.hex_60.hex_dc.Thm_GlobalTheory_IsLogBoundedScalar_comp
import Theorems.hex_6c.hex_c9.Thm_GlobalTheory_IsLogBounded_comp
import Theorems.hex_a2.hex_4a.Thm_GlobalTheory_mem_coordDivisor_iff_prod_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set
open scoped ComplexOrder MatrixOrder
open GlobalTheory
open Filter Metric Function Asymptotics
open scoped Topology
namespace GlobalTheory
namespace HasLogGrowth
theorem _root_.solution {κ X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {S : Finset κ} {w : X → κ → ℂ} {U : Set X} (hU : IsOpen U) {f : X → ℂ}
    (hf : HasLogGrowth S w U f) {p : X} (hp : p ∈ U) (hB : p ∈ coordDivisor S w)
    (hw : ∀ j ∈ S, ContinuousAt (fun x => w x j) p) :
    Tendsto (fun x => (∏ j ∈ S, w x j) * f x) (𝓝 p) (𝓝 0) := by
  obtain ⟨K, hK, hpK, hKU⟩ := exists_compact_subset hU hp
  obtain ⟨C, N, hC, hb⟩ := hf.exists_one_le hKU hK
  obtain ⟨k, hkS, hk0⟩ := hB
  have hφ := continuous_norm_mul_one_add_abs_log_pow N
  have hg : Tendsto (fun x => C * ∏ j ∈ S, (‖w x j‖ * (1 + |Real.log ‖w x j‖|) ^ (N + 1)))
      (𝓝 p) (𝓝 0) := by
    have : Tendsto (fun x => C * ∏ j ∈ S, (‖w x j‖ * (1 + |Real.log ‖w x j‖|) ^ (N + 1))) (𝓝 p)
        (𝓝 (C * ∏ j ∈ S, (‖w p j‖ * (1 + |Real.log ‖w p j‖|) ^ (N + 1)))) :=
      tendsto_const_nhds.mul (tendsto_finsetProd _ fun j hj => (hφ.tendsto _).comp (hw j hj).tendsto)
    rwa [Finset.prod_eq_zero hkS (by simp [hk0]), mul_zero] at this
  refine squeeze_zero_norm' ?_ hg
  filter_upwards [mem_interior_iff_mem_nhds.mp hpK] with x hx
  by_cases hxB : x ∈ coordDivisor S w
  · rw [mem_coordDivisor_iff_prod_eq_zero.mp hxB, zero_mul, norm_zero]
    exact mul_nonneg (by linarith) (Finset.prod_nonneg fun j _ => by positivity)
  · have hfx := hb x hx hxB
    have hW := logWeight_le_prod S (w x)
    have hW0 : 0 ≤ GlobalTheory.lwP₂ S (w x) := (logWeight_pos S (w x)).le
    have h1 : ‖f x‖ ≤ C * ∏ j ∈ S, (1 + |Real.log ‖w x j‖|) ^ (N + 1) := by
      calc ‖f x‖ ≤ C * GlobalTheory.lwP₂ S (w x) ^ N := hfx
        _ ≤ C * (∏ j ∈ S, (1 + |Real.log ‖w x j‖|)) ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW0 hW N) (by linarith)
        _ = C * ∏ j ∈ S, (1 + |Real.log ‖w x j‖|) ^ N := by rw [Finset.prod_pow]
        _ ≤ C * ∏ j ∈ S, (1 + |Real.log ‖w x j‖|) ^ (N + 1) := by
            refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun j _ => by positivity)
              fun j _ => pow_le_pow_right₀ ?_ (Nat.le_succ N)) (by linarith)
            linarith [abs_nonneg (Real.log ‖w x j‖)]
    calc ‖(∏ j ∈ S, w x j) * f x‖ = (∏ j ∈ S, ‖w x j‖) * ‖f x‖ := by rw [norm_mul, norm_prod]
      _ ≤ (∏ j ∈ S, ‖w x j‖) * (C * ∏ j ∈ S, (1 + |Real.log ‖w x j‖|) ^ (N + 1)) :=
          mul_le_mul_of_nonneg_left h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = C * ∏ j ∈ S, (‖w x j‖ * (1 + |Real.log ‖w x j‖|) ^ (N + 1)) := by
          rw [Finset.prod_mul_distrib]; ring
end HasLogGrowth
end GlobalTheory
