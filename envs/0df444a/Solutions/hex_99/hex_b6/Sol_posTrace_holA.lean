-- Prove2me | solution 1 for posTrace_holA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:25:39.885636+00:00
-- url     : https://prove2.me/submissions/0d3fbd03-b23e-467c-ad93-22ad868bb8f7

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_b6.hex_92.Thm_apply_zero_eq_inner
public import Theorems.hex_f5.hex_66.Thm_sum_norm_holW_apply_zero_le
public import Theorems.hex_5c.hex_6c.Thm_diagSum_holA
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball
public import Theorems.hex_8d.hex_0f.Thm_continuousOn_holW
public import Theorems.hex_a4.hex_f1.Thm_continuous_jac
public import Theorems.hex_73.hex_03.Thm_holW_mem_unitary
public import Theorems.hex_91.hex_b4.Thm_jac_nonneg


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    posTrace (holA G k r) = ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * π), jac G r θ) := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  have hJint : IntervalIntegrable (jac G r) volume 0 (2 * π) :=
    (continuous_jac hG hr).intervalIntegrable _ _
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun v => iSup_le fun hv => ?_
    rw [diagSum_holA k hG hr]
    refine ENNReal.ofReal_le_ofReal (intervalIntegral.integral_mono_on h2π ?_ hJint fun θ hθ => ?_)
    · have hsum : ContinuousOn (fun θ => ∑ i, ‖holW G k r θ (v i) 0‖ ^ 2)
          (Icc 0 (2 * π)) := by
        refine continuousOn_finset_sum _ fun i _ => ?_
        have h0 : ContinuousOn (fun θ => holW G k r θ (v i)) (Icc 0 (2 * π)) :=
          (continuousOn_holW k hG hr).clm_apply continuousOn_const
        have hc := (coordCLM 0).continuous.comp_continuousOn h0
        have hp := (hc.norm).pow 2
        exact hp.congr fun θ hθ => by simp [Function.comp_def, coordCLM_apply]
      exact ((continuous_jac hG hr).continuousOn.mul hsum).intervalIntegrable_of_Icc h2π
    · calc jac G r θ * ∑ i, ‖holW G k r θ (v i) 0‖ ^ 2 ≤ jac G r θ * 1 :=
            mul_le_mul_of_nonneg_left (sum_norm_holW_apply_zero_le k hG hr hθ hv)
              (jac_nonneg hr.1 θ)
        _ = jac G r θ := mul_one _
  · -- the first `n` basis vectors
    let b : HilbertBasis ℕ ℂ L2N := default
    let u : (n : ℕ) → Fin n → L2N := fun n i => b i
    have hu : ∀ n, Orthonormal ℂ (u n) := fun n =>
      b.orthonormal.comp _ Fin.val_injective
    set F : ℕ → ℝ → ℝ := fun n θ => jac G r θ * ∑ i, ‖holW G k r θ (u n i) 0‖ ^ 2 with hF
    have hlim : Tendsto (fun n => ∫ θ in (0 : ℝ)..(2 * π), F n θ) atTop
        (𝓝 (∫ θ in (0 : ℝ)..(2 * π), jac G r θ)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (jac G r) ?_ ?_
        hJint ?_
      · refine Eventually.of_forall fun n => ?_
        have hsum : ContinuousOn (fun θ => ∑ i, ‖holW G k r θ (u n i) 0‖ ^ 2)
            (Icc 0 (2 * π)) := by
          refine continuousOn_finset_sum _ fun i _ => ?_
          have h0 : ContinuousOn (fun θ => holW G k r θ (u n i)) (Icc 0 (2 * π)) :=
            (continuousOn_holW k hG hr).clm_apply continuousOn_const
          have hc := (coordCLM 0).continuous.comp_continuousOn h0
          have hp := (hc.norm).pow 2
          exact hp.congr fun θ hθ => by simp [Function.comp_def, coordCLM_apply]
        have hc : ContinuousOn (F n) (Icc 0 (2 * π)) := by
          convert (continuous_jac hG hr).continuousOn.mul hsum using 1 <;> rfl
        rw [uIoc_of_le h2π]
        exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      · refine Eventually.of_forall fun n => Eventually.of_forall fun θ hθ => ?_
        rw [uIoc_of_le h2π] at hθ
        have hθ' := Ioc_subset_Icc_self hθ
        have h1 := sum_norm_holW_apply_zero_le k hG hr hθ' (hu n)
        have h0 : 0 ≤ ∑ i, ‖holW G k r θ (u n i) 0‖ ^ 2 := by positivity
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (jac_nonneg hr.1 θ) h0)]
        calc jac G r θ * ∑ i, ‖holW G k r θ (u n i) 0‖ ^ 2 ≤ jac G r θ * 1 :=
              mul_le_mul_of_nonneg_left h1 (jac_nonneg hr.1 θ)
          _ = jac G r θ := mul_one _
      · refine Eventually.of_forall fun θ hθ => ?_
        rw [uIoc_of_le h2π] at hθ
        have hθ' := Ioc_subset_Icc_self hθ
        have hU := holW_mem_unitary k isOpen_ball hG (circ_mem_ball hr) hθ'
        set w := star (holW G k r θ) e0 with hw
        have hw1 : ‖w‖ = 1 := by
          rw [hw, ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem hU)]
          simp [e0, lp.norm_single]
        have hsum : HasSum (fun i => ‖⟪b i, w⟫_ℂ‖ ^ 2) 1 := by
          have := lp.hasSum_norm (p := 2) (by norm_num) (b.repr w)
          simp only [HilbertBasis.repr_apply_apply, LinearIsometryEquiv.norm_map, hw1] at this
          norm_num at this
          exact this
        have hterm : ∀ n, ∑ i : Fin n, ‖holW G k r θ (u n i) 0‖ ^ 2 =
            ∑ i ∈ Finset.range n, ‖⟪b i, w⟫_ℂ‖ ^ 2 := by
          intro n
          rw [← Fin.sum_univ_eq_sum_range (fun i => ‖⟪b i, w⟫_ℂ‖ ^ 2) n]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [apply_zero_eq_inner, norm_inner_symm]
        have := (hsum.tendsto_sum_nat).const_mul (jac G r θ)
        rw [mul_one] at this
        simpa only [hF, hterm] using this
    refine le_of_tendsto' (ENNReal.tendsto_ofReal hlim) fun n => ?_
    rw [← diagSum_holA k hG hr (u n)]
    exact le_iSup_of_le n (le_iSup_of_le (u n) (le_iSup_of_le (hu n) le_rfl))
