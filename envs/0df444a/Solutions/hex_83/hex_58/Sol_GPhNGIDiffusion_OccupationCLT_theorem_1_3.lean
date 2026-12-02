-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.theorem_1_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:31:45.521002+00:00
-- url     : https://prove2.me/submissions/7033edde-1042-48ce-8174-c62db5e311ef
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_ef.hex_3d.Thm_GPhNGIDiffusion_OccupationCLT_proposition_3_1
import Theorems.hex_d7.hex_1b.Thm_GPhNGIDiffusion_OccupationCLT_invariant_moment_four
import Theorems.hex_fb.hex_9e.Thm_GPhNGIDiffusion_OccupationCLT_uniform_second_moment
import Theorems.hex_04.hex_c8.Thm_GPhNGIDiffusion_OccupationCLT_dynkin_martingale_clt
import Theorems.hex_48.hex_69.Thm_GPhNGIDiffusion_OccupationCLT_solution_adapted
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal

namespace GPhNGIDiffusion.OccupationCLT.T13

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- Second moment of `L ∘ G` under `μ` when `G` grows quadratically and `μ` has a fourth moment. -/
lemma var_bound (L : E d →L[ℝ] E d) (G : E d → E d) (K : ℝ) (hK : 0 ≤ K)
    (hG : ∀ y, ‖G y‖ ≤ K * (1 + ‖y‖ ^ 2)) (μ : Measure (E d)) [IsProbabilityMeasure μ]
    (h4 : ∫⁻ y, ‖y‖ₑ ^ 4 ∂μ < ∞) :
    ∫⁻ y, ‖L (G y)‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (2 * (‖L‖ * K) ^ 2 * (1 + (∫⁻ y, ‖y‖ₑ ^ 4 ∂μ).toReal)) := by
  set K' := ‖L‖ * K with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set c := ENNReal.ofReal (2 * K' ^ 2) with hc
  have hpt : ∀ y, ‖L (G y)‖ₑ ^ 2 ≤ c + c * ‖y‖ₑ ^ 4 := by
    intro y
    have h1 : ‖L (G y)‖ ≤ K' * (1 + ‖y‖ ^ 2) := by
      calc ‖L (G y)‖ ≤ ‖L‖ * ‖G y‖ := L.le_opNorm _
        _ ≤ ‖L‖ * (K * (1 + ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left (hG y) (norm_nonneg _)
        _ = K' * (1 + ‖y‖ ^ 2) := by rw [hK']; ring
    have h2 : ‖L (G y)‖ ^ 2 ≤ 2 * K' ^ 2 + 2 * K' ^ 2 * ‖y‖ ^ 4 := by
      have h0 : 0 ≤ ‖L (G y)‖ := norm_nonneg _
      have h3 : ‖L (G y)‖ ^ 2 ≤ (K' * (1 + ‖y‖ ^ 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
      nlinarith [sq_nonneg (‖y‖ ^ 2 - 1), sq_nonneg K']
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), hc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  have hm : Measurable fun y : E d => ‖y‖ₑ ^ 4 := measurable_enorm.pow_const 4
  calc ∫⁻ y, ‖L (G y)‖ₑ ^ 2 ∂μ ≤ ∫⁻ y, (c + c * ‖y‖ₑ ^ 4) ∂μ := lintegral_mono hpt
    _ = c + c * ∫⁻ y, ‖y‖ₑ ^ 4 ∂μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hm]
    _ = ENNReal.ofReal (2 * K' ^ 2 * (1 + (∫⁻ y, ‖y‖ₑ ^ 4 ∂μ).toReal)) := by
        rw [← ENNReal.ofReal_toReal h4.ne, hc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.toReal_ofReal]
        · ring_nf
        · exact ENNReal.toReal_nonneg

lemma tendsto_inv_sqrt : Tendsto (fun t : ℝ≥0 => (Real.sqrt t)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ≥0 => (t : ℝ)) atTop atTop := by
    exact tendsto_atTop_mono (fun t => le_rfl) (NNReal.tendsto_coe_atTop.2 tendsto_id)
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp h1)

variable {Ω : Type*} [MeasurableSpace Ω]

lemma tendstoInMeasure_div_sqrt (P : Measure Ω) (Y : ℝ≥0 → Ω → ℝ)
    (hYm : ∀ t, Measurable (Y t)) (K : ℝ) (hK : ∀ t, ∫⁻ ω, ‖Y t ω‖ₑ ∂P ≤ ENNReal.ofReal K) :
    TendstoInMeasure P (fun (t : ℝ≥0) ω => (Real.sqrt t)⁻¹ * Y t ω) atTop (fun _ => 0) := by
  refine tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    (fun (t : ℝ≥0) => (measurable_const.mul (hYm t)).aestronglyMeasurable)
    aestronglyMeasurable_const ?_
  have hb : ∀ t : ℝ≥0, eLpNorm ((fun ω => (Real.sqrt t)⁻¹ * Y t ω) - fun _ => (0 : ℝ)) 1 P ≤
      ENNReal.ofReal ((Real.sqrt t)⁻¹ * K) := by
    intro t
    have hz : ((fun ω => (Real.sqrt t)⁻¹ * Y t ω) - fun _ => (0 : ℝ)) =
        fun ω => (Real.sqrt t)⁻¹ * Y t ω := by funext ω; simp
    rw [hz, eLpNorm_one_eq_lintegral_enorm]
    have hs : 0 ≤ (Real.sqrt t)⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
    calc ∫⁻ ω, ‖(Real.sqrt t)⁻¹ * Y t ω‖ₑ ∂P
        = ∫⁻ ω, ENNReal.ofReal (Real.sqrt t)⁻¹ * ‖Y t ω‖ₑ ∂P := by
          congr 1; funext ω
          rw [enorm_mul, Real.enorm_of_nonneg hs]
      _ = ENNReal.ofReal (Real.sqrt t)⁻¹ * ∫⁻ ω, ‖Y t ω‖ₑ ∂P :=
          lintegral_const_mul _ (hYm t).enorm
      _ ≤ ENNReal.ofReal (Real.sqrt t)⁻¹ * ENNReal.ofReal K := by gcongr; exact hK t
      _ = ENNReal.ofReal ((Real.sqrt t)⁻¹ * K) := (ENNReal.ofReal_mul hs).symm
  have hlim : Tendsto (fun t : ℝ≥0 => ENNReal.ofReal ((Real.sqrt t)⁻¹ * K)) atTop (𝓝 0) := by
    have := (tendsto_inv_sqrt.mul_const K)
    rw [zero_mul] at this
    simpa using ENNReal.tendsto_ofReal this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) hb

set_option backward.isDefEq.respectTransparency false in
lemma tid_of_phi (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℝ≥0 → Ω → ℝ)
    (hY : ∀ t, AEMeasurable (Y t) P) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ∀ φ : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun t => ∫ ω, φ (Y t ω) ∂P) atTop (𝓝 (∫ z, φ z ∂ν))) :
    TendstoInDistribution Y atTop id (fun _ => P) ν where
  forall_aemeasurable := hY
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro φ
    simp only [ProbabilityMeasure.coe_mk, Measure.map_id]
    have : ∀ t, ∫ z, φ z ∂(P.map (Y t)) = ∫ ω, φ (Y t ω) ∂P := fun t =>
      integral_map (hY t) φ.continuous.aestronglyMeasurable
    simp_rw [this]
    exact h φ

set_option backward.isDefEq.respectTransparency false in
lemma phi_of_tid (P : Measure Ω) [IsProbabilityMeasure P] (Y : ℝ≥0 → Ω → ℝ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hT : TendstoInDistribution Y atTop id (fun _ => P) ν) (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun t => ∫ ω, φ (Y t ω) ∂P) atTop (𝓝 (∫ z, φ z ∂ν)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hT.tendsto) φ
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h
  have : ∀ t, ∫ z, φ z ∂(P.map (Y t)) = ∫ ω, φ (Y t ω) ∂P := fun t =>
    integral_map (hT.forall_aemeasurable t) φ.continuous.aestronglyMeasurable
  simp_rw [this] at h
  exact h

end GPhNGIDiffusion.OccupationCLT.T13


open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal Interval

namespace GPhNGIDiffusion.OccupationCLT.T13

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma path_ii (h : E d → ℝ) (hh : Measurable h) (K : ℝ) (hK : ∀ y, |h y| ≤ K)
    (γ : ℝ → E d) (hγ : Continuous γ) (a b : ℝ) :
    IntervalIntegrable (fun s => h (γ s)) volume a b := by
  refine (intervalIntegrable_const (c := K)).mono_fun
    (hh.comp hγ.measurable).aestronglyMeasurable ?_
  refine Eventually.of_forall fun s => ?_
  simp only [Real.norm_eq_abs]
  exact (hK _).trans (le_abs_self K)

lemma key_identity (I J mh a b : ℝ) (t : ℝ) (ht : 0 < t) (hIJ : I = J - t * mh) :
    -((Real.sqrt t)⁻¹ * (a - b - I)) + (Real.sqrt t)⁻¹ * (a - b) =
      Real.sqrt t * (t⁻¹ * J - mh) := by
  have hr : 0 < Real.sqrt t := Real.sqrt_pos.2 ht
  have hsq : t = Real.sqrt t ^ 2 := (Real.sq_sqrt ht.le).symm
  set r := Real.sqrt t
  rw [hIJ, hsq]
  field_simp
  ring

/-- First-moment bound for `f(X_t) − f(x)` from the quadratic growth of `f`. -/
lemma A_bound (P : Measure Ω) (Y : Ω → E d) (hY : Measurable Y) (f : E d → ℝ)
    (hfm : Measurable f) (c0 c1 : ℝ) (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (C2 : ℝ) (hC2 : 0 ≤ C2)
    (hf : ∀ y, |f y| ≤ c1 * (1 + ‖y‖ ^ 2)) (fx : ℝ)
    (hY2 : ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal C2) (hfx : |fx| ≤ c0)
    [IsProbabilityMeasure P] :
    ∫⁻ ω, ‖f (Y ω) - fx‖ₑ ∂P ≤ ENNReal.ofReal (c1 + c0 + c1 * C2) := by
  have hpt : ∀ ω, ‖f (Y ω) - fx‖ₑ ≤ ENNReal.ofReal (c1 + c0) + ENNReal.ofReal c1 * ‖Y ω‖ₑ ^ 2 := by
    intro ω
    have h1 : ‖f (Y ω) - fx‖ ≤ c1 + c0 + c1 * ‖Y ω‖ ^ 2 := by
      rw [Real.norm_eq_abs]
      calc |f (Y ω) - fx| ≤ |f (Y ω)| + |fx| := abs_sub _ _
        _ ≤ c1 * (1 + ‖Y ω‖ ^ 2) + c0 := add_le_add (hf _) hfx
        _ = c1 + c0 + c1 * ‖Y ω‖ ^ 2 := by ring
    rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h1
  have hm : Measurable fun ω => ‖Y ω‖ₑ ^ 2 := hY.enorm.pow_const 2
  calc ∫⁻ ω, ‖f (Y ω) - fx‖ₑ ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (c1 + c0) + ENNReal.ofReal c1 * ‖Y ω‖ₑ ^ 2) ∂P := lintegral_mono hpt
    _ = ENNReal.ofReal (c1 + c0) + ENNReal.ofReal c1 * ∫⁻ ω, ‖Y ω‖ₑ ^ 2 ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hm]
    _ ≤ ENNReal.ofReal (c1 + c0) + ENNReal.ofReal c1 * ENNReal.ofReal C2 := by gcongr
    _ = ENNReal.ofReal (c1 + c0 + c1 * C2) := by
        rw [← ENNReal.ofReal_mul hc1, ← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The CLT part, given the four ingredients. -/
lemma clt_part (M : Model d) (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (μ : Measure (E d)) [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ)
    (h : E d → ℝ) (hh : Measurable h) (hb : ∃ K : ℝ, ∀ y, |h y| ≤ K)
    (c1 : ℝ) (hc1 : 0 ≤ c1) (hdiff : Differentiable ℝ (steinSol P X μ h))
    (hf : ∀ y, |steinSol P X μ h y| ≤ c1 * (1 + ‖y‖ ^ 2))
    (C2 : ℝ) (hC2 : 0 < C2)
    (hU : ∀ (x : E d) (t : ℝ≥0), ∫⁻ ω, ‖X x t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (C2 * (1 + ‖x‖ ^ 2)))
    (x : E d) (φ : BoundedContinuousFunction ℝ ℝ) :
    Tendsto
      (fun t : ℝ≥0 => ∫ ω, φ (Real.sqrt t * (occAvg X h x t ω - ∫ y, h y ∂μ)) ∂P)
      atTop
      (𝓝 (∫ z, φ z ∂(gaussianReal 0
        (∫⁻ y, ‖mat M.σᵀ (gradient (steinSol P X μ h) y)‖ₑ ^ 2 ∂μ).toNNReal))) := by
  set f := steinSol P X μ h with hfdef
  set mh := ∫ y, h y ∂μ with hmh
  set v := (∫⁻ y, ‖mat M.σᵀ (gradient (steinSol P X μ h) y)‖ₑ ^ 2 ∂μ).toNNReal with hv
  obtain ⟨K, hK⟩ := hb
  have hlip := (drift_lipschitz M).1
  obtain ⟨-, hXm, hXj⟩ := solution_adapted M.g M.Cop.toNNReal hlip M.σ B hX.2.1.1 X hX.2.2 x
  have hpath : ∀ ω, Continuous fun s : ℝ => X x s.toNNReal ω :=
    fun ω => (hX.2.2 x ω).1.comp continuous_real_toNNReal
  have hfc : Continuous f := hdiff.continuous
  -- measurability of the time integral
  have hjm : Measurable (fun q : Ω × ℝ => h (X x q.2.toNNReal q.1) - mh) := by
    have h1 : Measurable (fun q : Ω × ℝ => ((q.2.toNNReal, q.1) : ℝ≥0 × Ω)) :=
      (measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst
    have h2 := hXj.comp h1
    exact (hh.comp h2).sub_const _
  have hIm : ∀ t : ℝ≥0,
      Measurable (fun ω => ∫ s in (0 : ℝ)..(t : ℝ), (h (X x s.toNNReal ω) - mh)) := by
    intro t
    have hm := hjm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 (t : ℝ)))
    have : (fun ω => ∫ s in (0 : ℝ)..(t : ℝ), (h (X x s.toNNReal ω) - mh)) =
        fun ω => ∫ s in Set.Ioc 0 (t : ℝ), (h (X x s.toNNReal ω) - mh) := by
      funext ω; rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
    rw [this]; exact hm.measurable
  set D : ℝ≥0 → Ω → ℝ := fun t ω => (Real.sqrt t)⁻¹ * (f (X x t ω) - f x -
    ∫ s in (0 : ℝ)..(t : ℝ), (h (X x s.toNNReal ω) - mh)) with hD
  set A : ℝ≥0 → Ω → ℝ := fun t ω => (Real.sqrt t)⁻¹ * (f (X x t ω) - f x) with hA
  have hDm : ∀ t, Measurable (D t) := fun t =>
    measurable_const.mul (((hfc.measurable.comp (hXm t)).sub_const _).sub (hIm t))
  have hAm : ∀ t, Measurable (A t) := fun t =>
    measurable_const.mul ((hfc.measurable.comp (hXm t)).sub_const _)
  -- `−D` converges to `N(0, v)`
  have hnegD : TendstoInDistribution (fun t ω => -D t ω) atTop id (fun _ => P)
      (gaussianReal 0 v) := by
    refine tid_of_phi P _ (fun t => (hDm t).neg.aemeasurable) _ (fun ψ => ?_)
    set ψn : BoundedContinuousFunction ℝ ℝ := ψ.compContinuous ⟨fun z => -z, continuous_neg⟩
    have h1 := dynkin_martingale_clt M P B X hX μ hμ h hh ⟨K, hK⟩ x ψn
    have heq : ∫ z, ψn z ∂(gaussianReal 0 v) = ∫ z, ψ z ∂(gaussianReal 0 v) := by
      have : ∫ z, ψn z ∂(gaussianReal 0 v) = ∫ z, ψ (-z) ∂(gaussianReal 0 v) := rfl
      rw [this, ← integral_map measurable_neg.aemeasurable ψ.continuous.aestronglyMeasurable,
        gaussianReal_map_neg, neg_zero]
    rw [heq] at h1
    exact h1
  -- `A → 0` in probability
  have hAt : TendstoInMeasure P A atTop (fun _ => 0) := by
    refine tendstoInMeasure_div_sqrt P (fun t ω => f (X x t ω) - f x)
      (fun t => (hfc.measurable.comp (hXm t)).sub_const _)
      (c1 + |f x| + c1 * (C2 * (1 + ‖x‖ ^ 2))) (fun t => ?_)
    exact A_bound P (X x t) (hXm t) f hfc.measurable |f x| c1 (abs_nonneg _) hc1
      (C2 * (1 + ‖x‖ ^ 2)) (by positivity) hf (f x) (hU x t) le_rfl
  -- Slutsky
  have hS := hnegD.add_of_tendstoInMeasure_const hAt (fun t => (hAm t).aemeasurable)
  have hlim : (fun ω : ℝ => id ω + 0) = id := by funext ω; simp
  rw [hlim] at hS
  have hφ := phi_of_tid P _ _ hS φ
  refine hφ.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  congr 1; funext ω
  have ht' : (0 : ℝ) < t := ht
  simp only [Pi.add_apply, hD, hA, occAvg]
  congr 1
  refine key_identity _ _ mh _ _ (t : ℝ) ht' ?_
  rw [intervalIntegral.integral_sub (path_ii h hh K hK _ (hpath ω) _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_zero]

theorem thm13 (M : Model d) (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (μ : Measure (E d)) [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : E d → ℝ, Measurable h → (∃ K : ℝ, ∀ y, |h y| ≤ K) →
      Differentiable ℝ (steinSol P X μ h) ∧
      (∫⁻ y, ‖mat M.σᵀ (gradient (steinSol P X μ h) y)‖ₑ ^ 2 ∂μ
          ≤ ENNReal.ofReal (C * supNorm h ^ 2)) ∧
      ∀ (x : E d) (φ : BoundedContinuousFunction ℝ ℝ),
        Tendsto
          (fun t : ℝ≥0 => ∫ ω, φ (Real.sqrt t * (occAvg X h x t ω - ∫ y, h y ∂μ)) ∂P)
          atTop
          (𝓝 (∫ z, φ z ∂(gaussianReal 0
            (∫⁻ y, ‖mat M.σᵀ (gradient (steinSol P X μ h) y)‖ₑ ^ 2 ∂μ).toNNReal))) := by
  have := hX.1
  obtain ⟨C1, hC1, hP31⟩ := proposition_3_1 M P B X hX μ hμ
  have h4 := invariant_moment_four M P B X hX μ hμ
  obtain ⟨C2, hC2, hU⟩ := uniform_second_moment M P B X hX
  set m4 := (∫⁻ y, ‖y‖ₑ ^ 4 ∂μ).toReal with hm4
  have hm40 : 0 ≤ m4 := ENNReal.toReal_nonneg
  refine ⟨2 * (‖mat M.σᵀ‖ * C1) ^ 2 * (1 + m4) + 1, by positivity, fun h hh hb => ?_⟩
  obtain ⟨hdiff, hbd⟩ := hP31 h hh hb
  have hS : 0 ≤ supNorm h := ENNReal.toReal_nonneg
  refine ⟨hdiff, ?_, fun x φ => ?_⟩
  · calc ∫⁻ y, ‖mat M.σᵀ (gradient (steinSol P X μ h) y)‖ₑ ^ 2 ∂μ
        ≤ ENNReal.ofReal (2 * (‖mat M.σᵀ‖ * (C1 * supNorm h)) ^ 2 * (1 + m4)) :=
          var_bound (mat M.σᵀ) (gradient (steinSol P X μ h)) (C1 * supNorm h) (by positivity)
            (fun y => (hbd y).2) μ h4
      _ ≤ ENNReal.ofReal ((2 * (‖mat M.σᵀ‖ * C1) ^ 2 * (1 + m4) + 1) * supNorm h ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [sq_nonneg (supNorm h)]
  · exact clt_part M P B X hX μ hμ h hh hb (C1 * supNorm h) (by positivity) hdiff
      (fun y => (hbd y).1) C2 hC2 hU x φ

end GPhNGIDiffusion.OccupationCLT.T13

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal NNReal
open GPhNGIDiffusion.OccupationCLT

theorem solution {d : ℕ} (M : Model d) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d) (hX : IsDiffusion M P B X)
    (μ : Measure (E d)) [IsProbabilityMeasure μ] (hμ : IsInvariant P X μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : E d → ℝ, Measurable h → (∃ K : ℝ, ∀ y, |h y| ≤ K) →
      Differentiable ℝ (steinSol P X μ h) ∧
      (∫⁻ y, ‖mat M.σᵀ (gradient (steinSol P X μ h) y)‖ₑ ^ 2 ∂μ
          ≤ ENNReal.ofReal (C * supNorm h ^ 2)) ∧
      ∀ (x : E d) (φ : BoundedContinuousFunction ℝ ℝ),
        Tendsto
          (fun t : ℝ≥0 => ∫ ω, φ (Real.sqrt t * (occAvg X h x t ω - ∫ y, h y ∂μ)) ∂P)
          atTop
          (𝓝 (∫ z, φ z ∂(gaussianReal 0
            (∫⁻ y, ‖mat M.σᵀ (gradient (steinSol P X μ h) y)‖ₑ ^ 2 ∂μ).toNNReal))) :=
  GPhNGIDiffusion.OccupationCLT.T13.thm13 M P B X hX μ hμ
