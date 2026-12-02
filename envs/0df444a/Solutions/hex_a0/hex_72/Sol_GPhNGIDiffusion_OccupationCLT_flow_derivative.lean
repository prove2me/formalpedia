-- Prove2me | solution 1 for GPhNGIDiffusion.OccupationCLT.flow_derivative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:44:45.955938+00:00
-- url     : https://prove2.me/submissions/37994af2-7497-4b0f-9756-0cb765b79cc1

import Mathlib
import Definitions.hex_de.hex_7b.Def_GPhNGIDiffusion_OccupationCLT_Diffusion
import Theorems.hex_ef.hex_4f.Thm_GPhNGIDiffusion_OccupationCLT_drift_lipschitz
import Definitions.hex_bc.hex_73.Def_GPhNGIDiffusion_OccupationCLT_Jacobian
import Theorems.hex_3b.hex_7c.Thm_GPhNGIDiffusion_OccupationCLT_hyperplane_time_null


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.BS

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- Picard iterates for `u t = y + ∫₀ᵗ b s (u s + F s) ds`. -/
noncomputable def tpic (b : ℝ → E d → E d) (F : ℝ → E d) (y : E d) : ℕ → ℝ → E d
  | 0 => fun _ => y
  | k + 1 => fun t => y + ∫ s in (0:ℝ)..t, b s (tpic b F y k s + F s)

lemma tpic_cont (b : ℝ → E d → E d)
    (hint : ∀ f : ℝ → E d, Continuous f → ∀ a c, IntervalIntegrable (fun s => b s (f s)) volume a c)
    (F : ℝ → E d) (hF : Continuous F) (y : E d) :
    ∀ k, Continuous (tpic b F y k) := by
  intro k
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (fun a c => hint _ (ih.add hF) a c) 0)

lemma tpic_diff (b : ℝ → E d → E d) (L : ℝ) (hL : 0 ≤ L)
    (hbL : ∀ s u v, ‖b s u - b s v‖ ≤ L * ‖u - v‖)
    (hint : ∀ f : ℝ → E d, Continuous f → ∀ a c, IntervalIntegrable (fun s => b s (f s)) volume a c)
    (F : ℝ → E d) (hF : Continuous F) (y : E d) (n M₀ : ℝ)
    (hM : ∀ s ∈ Icc 0 n, ‖b s (y + F s)‖ ≤ M₀) :
    ∀ k : ℕ, ∀ t ∈ Icc 0 n,
      ‖tpic b F y (k + 1) t - tpic b F y k t‖ ≤ M₀ * L ^ k * t ^ (k + 1) / (k + 1).factorial := by
  have hpc := tpic_cont b hint F hF y
  intro k
  induction k with
  | zero =>
    intro t ht
    simp only [tpic, add_sub_cancel_left, pow_zero, mul_one, zero_add, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => b s (y + F s)) (C := M₀) (fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact hM s ⟨hs.1.le, hs.2.trans ht.2⟩)
    rwa [sub_zero, abs_of_nonneg ht.1] at this
  | succ k ih =>
    intro t ht
    have e : tpic b F y (k + 1 + 1) t - tpic b F y (k + 1) t =
        ∫ s in (0:ℝ)..t, (b s (tpic b F y (k + 1) s + F s) - b s (tpic b F y k s + F s)) := by
      have i1 : IntervalIntegrable (fun s => b s (tpic b F y (k + 1) s + F s)) volume 0 t :=
        hint _ ((hpc (k + 1)).add hF) _ _
      have i2 : IntervalIntegrable (fun s => b s (tpic b F y k s + F s)) volume 0 t :=
        hint _ ((hpc k).add hF) _ _
      rw [intervalIntegral.integral_sub i1 i2]
      show (y + ∫ s in (0:ℝ)..t, b s (tpic b F y (k + 1) s + F s)) -
        (y + ∫ s in (0:ℝ)..t, b s (tpic b F y k s + F s)) = _
      abel
    rw [e]
    have hbound : ∀ s ∈ Ioc (0:ℝ) t,
        ‖b s (tpic b F y (k + 1) s + F s) - b s (tpic b F y k s + F s)‖ ≤
          L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial) := by
      intro s hs
      refine (hbL _ _ _).trans ?_
      rw [add_sub_add_right_eq_sub]
      exact mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le, hs.2.trans ht.2⟩) hL
    have hgi : IntervalIntegrable
        (fun s : ℝ => L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial)) volume 0 t :=
      (continuous_const.mul ((continuous_const.mul (continuous_pow (k + 1))).div_const
        _)).intervalIntegrable 0 t
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.1
      (Eventually.of_forall fun s hs => hbound s hs) hgi
    refine h1.trans (le_of_eq ?_)
    have e2 : ∫ s in (0:ℝ)..t, L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial) =
        L * M₀ * L ^ k / (k + 1).factorial * ∫ s in (0:ℝ)..t, s ^ (k + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext s; ring
    rw [e2, integral_pow]
    have hf : ((k + 1 + 1).factorial : ℝ) = (k + 2) * (k + 1).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf]
    have : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

/-- Existence of a global solution of `u t = y + ∫₀ᵗ b(u s + F s) ds` on `[0, ∞)`. -/
lemma texists_fixed (b : ℝ → E d → E d) (L : ℝ) (hL : 0 ≤ L)
    (hbL : ∀ s u v, ‖b s u - b s v‖ ≤ L * ‖u - v‖) (hb0 : ∀ s v, ‖b s v‖ ≤ L * ‖v‖)
    (hint : ∀ f : ℝ → E d, Continuous f → ∀ a c, IntervalIntegrable (fun s => b s (f s)) volume a c)
    (hint' : ∀ f : ℝ → E d, ∀ n : ℝ, 0 ≤ n → ContinuousOn f (Icc 0 n) →
      IntervalIntegrable (fun s => b s (f s)) volume 0 n)
    (F : ℝ → E d) (hF : Continuous F) (y : E d) :
    ∃ u : ℝ → E d, (∀ n : ℝ, ContinuousOn u (Icc 0 n)) ∧
      ∀ t : ℝ, 0 ≤ t → u t = y + ∫ s in (0:ℝ)..t, b s (u s + F s) := by
  have hpc := tpic_cont b hint F hF y
  -- uniform bounds on `[0, n]`
  have key : ∀ n : ℝ, 0 ≤ n → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ t ∈ Icc 0 n, ∃ v : E d, Tendsto (fun k => tpic b F y k t) atTop (𝓝 v) ∧
        ∀ k, dist (tpic b F y k t) v ≤ δ k := by
    intro n hn
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0:ℝ)) (b := n)).exists_bound_of_continuousOn
      ((continuous_const.add hF).continuousOn)
    set M₀ := L * max M₁ 0 with hM₀
    have hM : ∀ s ∈ Icc 0 n, ‖b s (y + F s)‖ ≤ M₀ := fun s hs =>
      (hb0 s _).trans (mul_le_mul_of_nonneg_left ((hM₁ s hs).trans (le_max_left _ _)) hL)
    have hM0 : 0 ≤ M₀ := mul_nonneg hL (le_max_right _ _)
    set D : ℕ → ℝ := fun k => M₀ * n * ((L * n) ^ k / k.factorial) with hD
    have hDs : Summable D := (Real.summable_pow_div_factorial (L * n)).mul_left (M₀ * n)
    have hstep : ∀ t ∈ Icc 0 n, ∀ k, dist (tpic b F y k t) (tpic b F y (k + 1) t) ≤ D k := by
      intro t ht k
      rw [dist_comm, dist_eq_norm]
      refine (tpic_diff b L hL hbL hint F hF y n M₀ hM k t ht).trans ?_
      simp only [hD]
      have h1 : t ^ (k + 1) ≤ n ^ (k + 1) := pow_le_pow_left₀ ht.1 ht.2 _
      have h2 : (k.factorial : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
      have h3 : (0:ℝ) < k.factorial := by positivity
      rw [mul_pow, div_le_iff₀ (by positivity)]
      calc M₀ * L ^ k * t ^ (k + 1) ≤ M₀ * L ^ k * n ^ (k + 1) := by
            apply mul_le_mul_of_nonneg_left h1; positivity
        _ = M₀ * n * (L ^ k * n ^ k / k.factorial) * k.factorial := by
            field_simp; ring
        _ ≤ M₀ * n * (L ^ k * n ^ k / k.factorial) * (k + 1).factorial := by
            apply mul_le_mul_of_nonneg_left h2; positivity
    refine ⟨fun k => ∑' m, D (k + m), ?_, fun t ht => ?_⟩
    · have := tendsto_sum_nat_add D
      simpa only [add_comm] using this
    · have hc : CauchySeq (fun k => tpic b F y k t) := cauchySeq_of_dist_le_of_summable D (hstep t ht) hDs
      obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨v, hv, fun k => dist_le_tsum_of_dist_le_of_tendsto D (hstep t ht) hDs hv k⟩
  -- the limit
  have hlim : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => tpic b F y k t) atTop
      (𝓝 (limUnder atTop (fun k => tpic b F y k t))) := by
    intro t ht
    obtain ⟨δ, -, hδ⟩ := key t ht
    obtain ⟨v, hv, -⟩ := hδ t ⟨ht, le_rfl⟩
    exact tendsto_nhds_limUnder ⟨v, hv⟩
  set u : ℝ → E d := fun t => limUnder atTop (fun k => tpic b F y k t) with hu
  have hunif : ∀ n : ℝ, 0 ≤ n → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ t ∈ Icc 0 n, ∀ k, dist (tpic b F y k t) (u t) ≤ δ k := by
    intro n hn
    obtain ⟨δ, hδ0, hδ⟩ := key n hn
    refine ⟨δ, hδ0, fun t ht k => ?_⟩
    obtain ⟨v, hv, hvk⟩ := hδ t ht
    have : u t = v := tendsto_nhds_unique (hlim t ht.1) hv
    rw [this]; exact hvk k
  have hcont : ∀ n : ℝ, ContinuousOn u (Icc 0 n) := by
    intro n
    rcases lt_or_ge n 0 with hn | hn
    · rw [Icc_eq_empty (by linarith)]; exact continuousOn_empty _
    obtain ⟨δ, hδ0, hδ⟩ := hunif n hn
    have hU : TendstoUniformlyOn (fun k => tpic b F y k) u atTop (Icc 0 n) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(tendsto_order.1 hδ0).2 ε hε] with k hk t ht
      rw [dist_comm]; exact lt_of_le_of_lt (hδ t ht k) hk
    exact hU.continuousOn (Frequently.of_forall fun k => (hpc k).continuousOn)
  refine ⟨u, hcont, fun t ht => ?_⟩
  obtain ⟨δ, hδ0, hδ⟩ := hunif t ht
  have hA : Tendsto (fun k => tpic b F y (k + 1) t) atTop (𝓝 (u t)) :=
    (hlim t ht).comp (tendsto_add_atTop_nat 1)
  have hint_u : IntervalIntegrable (fun s => b s (u s + F s)) volume 0 t := by
    exact hint' _ t ht ((hcont t).add hF.continuousOn)
  have hB : Tendsto (fun k => tpic b F y (k + 1) t) atTop
      (𝓝 (y + ∫ s in (0:ℝ)..t, b s (u s + F s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ k, ‖tpic b F y (k + 1) t - (y + ∫ s in (0:ℝ)..t, b s (u s + F s))‖ ≤
        L * δ k * t := by
      intro k
      have e : tpic b F y (k + 1) t - (y + ∫ s in (0:ℝ)..t, b s (u s + F s)) =
          ∫ s in (0:ℝ)..t, (b s (tpic b F y k s + F s) - b s (u s + F s)) := by
        have i1 : IntervalIntegrable (fun s => b s (tpic b F y k s + F s)) volume 0 t :=
          hint _ ((hpc k).add hF) _ _
        rw [intervalIntegral.integral_sub i1 hint_u]
        show (y + ∫ s in (0:ℝ)..t, b s (tpic b F y k s + F s)) - _ = _
        abel
      rw [e]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun s => b s (tpic b F y k s + F s) - b s (u s + F s)) (C := L * δ k) (fun s hs => by
          rw [uIoc_of_le ht] at hs
          refine (hbL _ _ _).trans ?_
          rw [add_sub_add_right_eq_sub, ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hδ s ⟨hs.1.le, hs.2⟩ k) hL)
      rwa [sub_zero, abs_of_nonneg ht] at this
    refine squeeze_zero (fun k => norm_nonneg _) hle ?_
    have := (hδ0.const_mul L).mul_const t
    simpa using this
  exact tendsto_nhds_unique hA hB

end GPhNGIDiffusion.OccupationCLT.BS


open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.IM4

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Integral Grönwall. -/
lemma gronwall_int {u α : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hu : Continuous u)
    (hα : MonotoneOn α (Set.Ici 0))
    (h : ∀ t, 0 ≤ t → u t ≤ α t + L * ∫ s in (0:ℝ)..t, u s)
    (T : ℝ) (hT : 0 ≤ T) : u T ≤ α T * Real.exp (L * T) := by
  set f : ℝ → ℝ := fun t => α T + L * ∫ s in (0:ℝ)..t, u s with hf
  have hderiv : ∀ t, HasDerivAt f (L * u t) t := by
    intro t
    have := intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 t)
      (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt
    exact (this.const_mul L).const_add _
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun t => (hderiv t).continuousAt
  have key := le_gronwallBound_of_liminf_deriv_right_le (f := f) (f' := fun t => L * u t)
    (δ := α T) (K := L) (ε := 0) (a := 0) (b := T) hfc.continuousOn
    (fun x _ r hr => (hderiv x).hasDerivWithinAt.liminf_right_slope_le hr)
    (by simp [hf]) (by
      intro x hx
      have h1 := h x hx.1
      have h2 : α x ≤ α T := hα hx.1 hT hx.2.le
      simp only [hf, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (show u x ≤ α T + L * ∫ s in (0:ℝ)..x, u s by linarith) hL])
    T ⟨hT, le_rfl⟩
  rw [sub_zero, gronwallBound_ε0] at key
  have := h T hT
  simp only [hf] at key
  linarith

lemma Cop_nonneg (M : Model d) : 0 ≤ M.Cop := by unfold Model.Cop; positivity

/-- The solution flow is Lipschitz in the initial condition: `|X^x_t − X^y_t| ≤ |x−y| e^{C_op t}`. -/
lemma flow_lip (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (x y : E d) (ω : Ω) (T : ℝ) (hT : 0 ≤ T) :
    ‖X x T.toNNReal ω - X y T.toNNReal ω‖ ≤ ‖x - y‖ * Real.exp (M.Cop * T) := by
  have hlip := (drift_lipschitz M).1
  have hL := Cop_nonneg M
  set u : ℝ → ℝ := fun s => ‖X x s.toNNReal ω - X y s.toNNReal ω‖ with hu
  have hcx : Continuous fun s : ℝ => X x s.toNNReal ω := (hsol x ω).1.comp continuous_real_toNNReal
  have hcy : Continuous fun s : ℝ => X y s.toNNReal ω := (hsol y ω).1.comp continuous_real_toNNReal
  have huc : Continuous u := continuous_norm.comp (hcx.sub hcy)
  have hgc : Continuous M.g := hlip.continuous
  refine gronwall_int (α := fun _ => ‖x - y‖) hL huc (fun _ _ _ _ _ => le_rfl) ?_ T hT
  intro s hs
  have hsx := (hsol x ω).2 s.toNNReal
  have hsy := (hsol y ω).2 s.toNNReal
  rw [Real.coe_toNNReal s hs] at hsx hsy
  have hix : IntervalIntegrable (fun r : ℝ => M.g (X x r.toNNReal ω)) volume 0 s :=
    (hgc.comp hcx).intervalIntegrable _ _
  have hiy : IntervalIntegrable (fun r : ℝ => M.g (X y r.toNNReal ω)) volume 0 s :=
    (hgc.comp hcy).intervalIntegrable _ _
  have hdiff : X x s.toNNReal ω - X y s.toNNReal ω = (x - y) +
      ∫ r in (0 : ℝ)..s, (M.g (X x r.toNNReal ω) - M.g (X y r.toNNReal ω)) := by
    rw [hsx, hsy, intervalIntegral.integral_sub hix hiy]; abel
  have hbound : ‖∫ r in (0 : ℝ)..s, (M.g (X x r.toNNReal ω) - M.g (X y r.toNNReal ω))‖ ≤
      M.Cop * ∫ r in (0 : ℝ)..s, u r := by
    refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hs
      ((continuous_norm.comp ((hgc.comp hcx).sub (hgc.comp hcy))).intervalIntegrable _ _)
      ((continuous_const.mul huc).intervalIntegrable _ _) fun r _ => ?_
    have := hlip.norm_sub_le (X x r.toNNReal ω) (X y r.toNNReal ω)
    rwa [Real.coe_toNNReal _ hL] at this
  show u s ≤ ‖x - y‖ + M.Cop * ∫ r in (0 : ℝ)..s, u r
  simp only [hu]
  rw [hdiff]
  exact (norm_add_le _ _).trans (by linarith)

lemma flow_cont (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (t : ℝ≥0) (ω : Ω) : Continuous fun x => X x t ω := by
  have h : ∀ x y, dist (X x t ω) (X y t ω) ≤ (Real.exp (M.Cop * t)).toNNReal * dist x y := by
    intro x y
    have := flow_lip M B X hsol x y ω t t.2
    rw [Real.toNNReal_coe] at this
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
    linarith
  exact (LipschitzWith.of_dist_le_mul h).continuous

lemma joint_meas (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (hXm : ∀ x s, Measurable (X x s)) (t : ℝ≥0) :
    Measurable (fun p : E d × Ω => X p.1 t p.2) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun x ω => X x t ω)
    (fun ω => flow_cont M B X hsol t ω) (fun x => hXm x t)
  exact h

/-- Function-level invariance: `∫ E h(X^y_t) μ(dy) = ∫ h dμ` for measurable `h ≥ 0`. -/
lemma invariant_lintegral (P : Measure Ω) [IsProbabilityMeasure P] (X : E d → ℝ≥0 → Ω → E d)
    (t : ℝ≥0) (hjoint : Measurable (fun p : E d × Ω => X p.1 t p.2))
    (μ : Measure (E d)) (hμ : IsInvariant P X μ) (h : E d → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ y, ∫⁻ ω, h (X y t ω) ∂P ∂μ = ∫⁻ y, h y ∂μ := by
  have hXm : ∀ y, Measurable (X y t) := fun y => hjoint.comp measurable_prodMk_left
  set κ : E d → Measure (E d) := fun y => P.map (X y t) with hκdef
  have hκ : Measurable κ := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have hS : MeasurableSet {p : E d × Ω | X p.1 t p.2 ∈ A} := hjoint hA
    have h1 : Measurable fun y => P (Prod.mk y ⁻¹' {p : E d × Ω | X p.1 t p.2 ∈ A}) :=
      measurable_measure_prodMk_left hS
    have h2 : (fun y => κ y A) = fun y => P (Prod.mk y ⁻¹' {p : E d × Ω | X p.1 t p.2 ∈ A}) := by
      funext y
      simp only [hκdef]
      rw [Measure.map_apply (hXm y) hA]
      rfl
    rw [h2]; exact h1
  have hbind : μ.bind κ = μ := by
    ext A hA
    rw [Measure.bind_apply hA hκ.aemeasurable]
    simp only [hκdef]
    simp_rw [Measure.map_apply (hXm _) hA]
    exact hμ t A hA
  calc ∫⁻ y, ∫⁻ ω, h (X y t ω) ∂P ∂μ = ∫⁻ y, ∫⁻ z, h z ∂(κ y) ∂μ := by
        refine lintegral_congr fun y => ?_
        simp only [hκdef]
        rw [lintegral_map hh (hXm y)]
    _ = ∫⁻ z, h z ∂(μ.bind κ) := (Measure.lintegral_bind hκ.aemeasurable hh.aemeasurable).symm
    _ = ∫⁻ y, h y ∂μ := by rw [hbind]

end GPhNGIDiffusion.OccupationCLT.IM4


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.BS

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

open Matrix in
lemma matQ_apply (M : Model d) (y : E d) :
    mat M.Q y = eDot y • mat (M.R - M.α • 1) M.pE := by
  have h1 : (Matrix.vecMulVec M.p fun _ => (1:ℝ)) *ᵥ (WithLp.ofLp y) = (∑ j, y j) • M.p := by
    ext k; simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Finset.sum_mul, mul_comm]
  ext i
  simp only [mat, Model.Q, Matrix.ofLp_toEuclideanCLM, ← Matrix.mulVec_mulVec, h1,
    Matrix.mulVec_smul, Model.pE, eDot, PiLp.smul_apply, WithLp.ofLp_toLp, smul_eq_mul,
    Pi.smul_apply]

lemma eDot_sub (a b : E d) : eDot (a - b) = eDot a - eDot b := by
  simp [eDot, Finset.sum_sub_distrib]

lemma eDot_le (v : E d) : |eDot v| ≤ d * ‖v‖ := by
  unfold eDot
  calc |∑ i, v i| ≤ ∑ i, |v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, ‖v‖ := Finset.sum_le_sum fun i _ => by
        have := PiLp.norm_apply_le v i; rwa [Real.norm_eq_abs] at this
    _ = d * ‖v‖ := by simp

/-- The linearized drift with switching coefficient `θ`. -/
noncomputable def Alin (M : Model d) (θ : ℝ) (v : E d) : E d := -(mat M.R v) + θ • mat M.Q v

/-- The indicator of the upper half-space `{e′z > 0}`. -/
noncomputable def ind (z : E d) : ℝ := if 0 < eDot z then 1 else 0

lemma ind_mem (z : E d) : 0 ≤ ind z ∧ ind z ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma Alin_sub (M : Model d) (θ : ℝ) (v w : E d) : Alin M θ v - Alin M θ w = Alin M θ (v - w) := by
  unfold Alin; simp only [map_sub, smul_sub]; abel

lemma Alin_add (M : Model d) (θ : ℝ) (v w : E d) : Alin M θ (v + w) = Alin M θ v + Alin M θ w := by
  unfold Alin; simp only [map_add, smul_add]; abel

lemma Alin_smul (M : Model d) (θ c : ℝ) (v : E d) : Alin M θ (c • v) = c • Alin M θ v := by
  unfold Alin; simp only [map_smul, smul_add, smul_neg, smul_comm c θ]

lemma Alin_norm (M : Model d) (θ : ℝ) (hθ : 0 ≤ θ ∧ θ ≤ 1) (v : E d) :
    ‖Alin M θ v‖ ≤ M.Cop * ‖v‖ := by
  unfold Alin Model.Cop
  calc ‖-(mat M.R v) + θ • mat M.Q v‖ ≤ ‖mat M.R v‖ + ‖θ • mat M.Q v‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]
    _ ≤ ‖mat M.R‖ * ‖v‖ + 1 * (‖mat M.Q‖ * ‖v‖) := by
        gcongr
        · exact (mat M.R).le_opNorm v
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
          exact mul_le_mul hθ.2 ((mat M.Q).le_opNorm v) (norm_nonneg _) zero_le_one
    _ = _ := by ring

/-- Taylor remainder of the piecewise-linear drift. -/
lemma g_rem (M : Model d) (z z' : E d) :
    ‖M.g z' - M.g z - Alin M (ind z) (z' - z)‖ ≤
      ‖mat M.Q (z' - z)‖ * (if |eDot z| ≤ |eDot (z' - z)| then 1 else 0) := by
  set q := mat (M.R - M.α • 1) M.pE with hq
  set a := eDot z with ha
  set b := eDot z' with hb
  have e1 : M.g z' - M.g z - Alin M (ind z) (z' - z) =
      (max b 0 - max a 0 - ind z * (b - a)) • q := by
    unfold Model.g Alin
    rw [matQ_apply, eDot_sub, smul_smul, map_sub]
    rw [← hq, ← ha, ← hb]
    simp only [sub_smul, mul_comm (ind z)]
    abel
  have key : |max b 0 - max a 0 - ind z * (b - a)| ≤ |b - a| * (if |a| ≤ |b - a| then 1 else 0) := by
    unfold ind
    rw [← ha]
    by_cases h1 : 0 < a <;> by_cases h2 : 0 < b
    · rw [if_pos h1, max_eq_left h2.le, max_eq_left h1.le]
      have : b - a - 1 * (b - a) = 0 := by ring
      rw [this, abs_zero]; split_ifs <;> simp
    · have h2' : b ≤ 0 := not_lt.1 h2
      have hc : |a| ≤ |b - a| := by
        rw [abs_of_pos h1, abs_of_nonpos (by linarith)]; linarith
      rw [if_pos h1, max_eq_right h2', max_eq_left h1.le, if_pos hc, mul_one,
        abs_of_nonpos (by linarith : b - a ≤ 0)]
      rw [abs_le]; constructor <;> linarith
    · have h1' : a ≤ 0 := not_lt.1 h1
      have hc : |a| ≤ |b - a| := by
        rw [abs_of_nonpos h1', abs_of_pos (by linarith)]; linarith
      rw [if_neg h1, max_eq_left h2.le, max_eq_right h1', if_pos hc, mul_one,
        abs_of_pos (by linarith : 0 < b - a)]
      rw [abs_le]; constructor <;> linarith
    · have h1' : a ≤ 0 := not_lt.1 h1
      have h2' : b ≤ 0 := not_lt.1 h2
      rw [if_neg h1, max_eq_right h2', max_eq_right h1']
      have : (0:ℝ) - 0 - 0 * (b - a) = 0 := by ring
      rw [this, abs_zero]; split_ifs <;> simp
  rw [e1, matQ_apply, eDot_sub, ← ha, ← hb, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs]
  calc |max b 0 - max a 0 - ind z * (b - a)| * ‖q‖
      ≤ (|b - a| * (if |a| ≤ |b - a| then 1 else 0)) * ‖q‖ :=
        mul_le_mul_of_nonneg_right key (norm_nonneg _)
    _ = _ := by ring


lemma ii_Alin (M : Model d) (θ : ℝ → ℝ) (hθm : Measurable θ) (hθ : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1)
    (f : ℝ → E d) (a c : ℝ) (hf : ContinuousOn f (uIcc a c)) :
    IntervalIntegrable (fun s => Alin M (θ s) (f s)) volume a c := by
  obtain ⟨Mf, hMf⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf
  have hm : AEStronglyMeasurable (fun s => Alin M (θ s) (f s)) (volume.restrict (uIoc a c)) := by
    have hf' : AEStronglyMeasurable f (volume.restrict (uIoc a c)) :=
      (hf.aestronglyMeasurable measurableSet_uIcc).mono_set uIoc_subset_uIcc
    unfold Alin
    exact ((mat M.R).continuous.comp_aestronglyMeasurable hf').neg.add
      (hθm.aestronglyMeasurable.smul ((mat M.Q).continuous.comp_aestronglyMeasurable hf'))
  refine IntervalIntegrable.mono_fun' (g := fun _ => M.Cop * Mf) intervalIntegrable_const hm ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun s hs => ?_)
  exact (Alin_norm M _ (hθ s) _).trans
    (mul_le_mul_of_nonneg_left (hMf s (uIoc_subset_uIcc hs)) (IM4.Cop_nonneg M))

/-- Existence of a solution of the linearized equation `ξ_t = u + ∫₀ᵗ A_s ξ_s ds + σ p_t`. -/
lemma lin_exists (M : Model d) (σ : Matrix (Fin d) (Fin d) ℝ) (θ : ℝ → ℝ) (hθm : Measurable θ)
    (hθ : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1) (u : E d) (p : ℝ≥0 → E d) (hp : Continuous p) :
    ∃ ξ : ℝ≥0 → E d, Continuous ξ ∧ ∀ t : ℝ≥0,
      ξ t = u + (∫ s in (0:ℝ)..(t:ℝ), Alin M (θ s) (ξ s.toNNReal)) + mat σ (p t) := by
  have hL := IM4.Cop_nonneg M
  set F : ℝ → E d := fun s => mat σ (p s.toNNReal) with hF
  have hFc : Continuous F := (mat σ).continuous.comp (hp.comp continuous_real_toNNReal)
  obtain ⟨η, hη, hηe⟩ := texists_fixed (fun s v => Alin M (θ s) v) M.Cop hL
    (fun s v w => by rw [Alin_sub]; exact Alin_norm M _ (hθ s) _)
    (fun s v => Alin_norm M _ (hθ s) _)
    (fun f hf a c => ii_Alin M θ hθm hθ f a c hf.continuousOn)
    (fun f n hn hf => ii_Alin M θ hθm hθ f 0 n (by rwa [uIcc_of_le hn]))
    F hFc u
  refine ⟨fun t => η t + mat σ (p t), ?_, fun t => ?_⟩
  · refine Continuous.add ?_ ((mat σ).continuous.comp hp)
    rw [continuous_iff_continuousAt]
    intro t₀
    have h1 : ContinuousOn (fun t : ℝ≥0 => η t) (Iic (t₀ + 1)) := by
      refine (hη ((t₀ : ℝ) + 1)).comp NNReal.continuous_coe.continuousOn ?_
      intro t ht
      exact ⟨t.2, by have : t ≤ t₀ + 1 := ht; exact_mod_cast this⟩
    exact h1.continuousAt (Iic_mem_nhds (lt_add_one t₀))
  · simp only
    rw [hηe t t.2]
    congr 2
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    have hs0 : 0 ≤ s := by rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs; exact hs.1
    simp only [hF, Real.coe_toNNReal _ hs0]


lemma eDot_cont : Continuous (fun z : E d => eDot z) := by
  unfold eDot; fun_prop

lemma ind_meas : Measurable (fun z : E d => ind z) := by
  unfold ind
  exact Measurable.ite (measurableSet_lt measurable_const eDot_cont.measurable)
    measurable_const measurable_const

lemma g_cont (M : Model d) : Continuous M.g := (drift_lipschitz M).1.continuous

/-- Grönwall estimate for the first-order expansion of the solution map. -/
lemma deriv_est (M : Model d) (σ : Matrix (Fin d) (Fin d) ℝ) (x u : E d)
    (w p : ℝ≥0 → E d) (δ : ℝ) (y y₂ ξ : ℝ≥0 → E d)
    (hyc : Continuous y)
    (hye : ∀ t : ℝ≥0, y t = x + (∫ s in (0:ℝ)..(t:ℝ), M.g (y s.toNNReal)) + mat σ (w t))
    (hy₂c : Continuous y₂)
    (hy₂e : ∀ t : ℝ≥0, y₂ t = (x + δ • u) + (∫ s in (0:ℝ)..(t:ℝ), M.g (y₂ s.toNNReal)) +
      mat σ (w t + δ • p t))
    (hξc : Continuous ξ)
    (hξe : ∀ t : ℝ≥0, ξ t = u + (∫ s in (0:ℝ)..(t:ℝ), Alin M (ind (y s.toNNReal)) (ξ s.toNNReal)) +
      mat σ (p t))
    (t : ℝ≥0) :
    ‖y₂ t - y t - δ • ξ t‖ ≤
      (∫ s in (0:ℝ)..(t:ℝ), ‖M.g (y₂ s.toNNReal) - M.g (y s.toNNReal) -
        Alin M (ind (y s.toNNReal)) (y₂ s.toNNReal - y s.toNNReal)‖) * Real.exp (M.Cop * t) := by
  have hL := IM4.Cop_nonneg M
  set θ : ℝ → ℝ := fun s => ind (y s.toNNReal) with hθ
  have hθm : Measurable θ := ind_meas.comp (hyc.comp continuous_real_toNNReal).measurable
  have hθb : ∀ s, 0 ≤ θ s ∧ θ s ≤ 1 := fun s => ind_mem _
  have hgc := g_cont M
  have cy : Continuous (fun s : ℝ => y s.toNNReal) := hyc.comp continuous_real_toNNReal
  have cy₂ : Continuous (fun s : ℝ => y₂ s.toNNReal) := hy₂c.comp continuous_real_toNNReal
  have cξ : Continuous (fun s : ℝ => ξ s.toNNReal) := hξc.comp continuous_real_toNNReal
  set ρ : ℝ → E d := fun s => M.g (y₂ s.toNNReal) - M.g (y s.toNNReal) -
    Alin M (θ s) (y₂ s.toNNReal - y s.toNNReal) with hρ
  set e : ℝ → E d := fun s => y₂ s.toNNReal - y s.toNNReal - δ • ξ s.toNNReal with he
  have ce : Continuous e := (cy₂.sub cy).sub (cξ.const_smul δ)
  have iρ : ∀ a b : ℝ, IntervalIntegrable ρ volume a b := fun a b =>
    (((hgc.comp cy₂).sub (hgc.comp cy)).intervalIntegrable a b).sub
      (ii_Alin M θ hθm hθb _ a b (cy₂.sub cy).continuousOn)
  have inρ : ∀ a b : ℝ, IntervalIntegrable (fun s => ‖ρ s‖) volume a b := fun a b => (iρ a b).norm
  have iAe : ∀ a b : ℝ, IntervalIntegrable (fun s => Alin M (θ s) (e s)) volume a b :=
    fun a b => ii_Alin M θ hθm hθb _ a b ce.continuousOn
  -- the integral identity
  have hid : ∀ r : ℝ, 0 ≤ r → e r = ∫ s in (0:ℝ)..r, (Alin M (θ s) (e s) + ρ s) := by
    intro r hr
    have i1 : IntervalIntegrable (fun s => M.g (y₂ s.toNNReal)) volume 0 r :=
      (hgc.comp cy₂).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => M.g (y s.toNNReal)) volume 0 r :=
      (hgc.comp cy).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun s => Alin M (θ s) (ξ s.toNNReal)) volume 0 r :=
      ii_Alin M θ hθm hθb _ 0 r cξ.continuousOn
    have hpt : ∀ s, Alin M (θ s) (e s) + ρ s =
        M.g (y₂ s.toNNReal) - M.g (y s.toNNReal) - δ • Alin M (θ s) (ξ s.toNNReal) := by
      intro s
      simp only [he, hρ, ← Alin_sub, Alin_smul]
      abel
    have i3' : IntervalIntegrable (fun s => δ • Alin M (θ s) (ξ s.toNNReal)) volume 0 r :=
      i3.smul δ
    rw [intervalIntegral.integral_congr (fun s _ => hpt s),
      intervalIntegral.integral_sub (i1.sub i2) i3',
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_smul]
    have h1 := hy₂e r.toNNReal
    have h2 := hye r.toNNReal
    have h3 := hξe r.toNNReal
    rw [Real.coe_toNNReal _ hr] at h1 h2 h3
    simp only [he]
    rw [h1, h2, h3]
    simp only [map_add, map_smul, smul_add]
    abel
  -- Grönwall
  have hmono : MonotoneOn (fun r : ℝ => ∫ s in (0:ℝ)..r, ‖ρ s‖) (Ici 0) := by
    intro a ha b _ hab
    exact intervalIntegral.integral_mono_interval le_rfl ha hab
      (Eventually.of_forall fun s => norm_nonneg _) (inρ 0 b)
  have hineq : ∀ r : ℝ, 0 ≤ r → ‖e r‖ ≤ (∫ s in (0:ℝ)..r, ‖ρ s‖) +
      M.Cop * ∫ s in (0:ℝ)..r, ‖e s‖ := by
    intro r hr
    rw [hid r hr]
    refine (intervalIntegral.norm_integral_le_integral_norm hr).trans ?_
    have hb : ∀ s ∈ Icc (0:ℝ) r, ‖Alin M (θ s) (e s) + ρ s‖ ≤ M.Cop * ‖e s‖ + ‖ρ s‖ :=
      fun s _ => (norm_add_le _ _).trans (by gcongr; exact Alin_norm M _ (hθb s) _)
    refine (intervalIntegral.integral_mono_on hr ((iAe 0 r).add (iρ 0 r)).norm
      (((ce.norm.intervalIntegrable 0 r).const_mul M.Cop).add (inρ 0 r)) hb).trans (le_of_eq ?_)
    rw [intervalIntegral.integral_add ((ce.norm.intervalIntegrable 0 r).const_mul M.Cop) (inρ 0 r),
      intervalIntegral.integral_const_mul]
    ring
  have hg := IM4.gronwall_int (u := fun r => ‖e r‖) (α := fun r => ∫ s in (0:ℝ)..r, ‖ρ s‖) hL
    ce.norm hmono hineq t t.2
  simp only [he, Real.toNNReal_coe] at hg
  exact hg

end GPhNGIDiffusion.OccupationCLT.BS


open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.AdaptedWork

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Grid times `t_k = k t / N`. -/
noncomputable def tk (t : ℝ≥0) (N k : ℕ) : ℝ≥0 := (k : ℝ≥0) * t / (N : ℝ≥0)

/-- The Euler scheme on the grid `t_k = k t/N`. -/
noncomputable def euler (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d)
    (x : E d) (t : ℝ≥0) (N : ℕ) : ℕ → Ω → E d
  | 0 => fun ω => x + mat σ (B 0 ω)
  | k + 1 => fun ω => euler b σ B x t N k ω + ((t : ℝ) / N) • b (euler b σ B x t N k ω)
      + mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)

lemma tk_le (t : ℝ≥0) (N k : ℕ) (hk : k ≤ N) : tk t N k ≤ t := by
  unfold tk
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp
  · rw [div_le_iff₀ (by exact_mod_cast hN)]
    calc (k : ℝ≥0) * t ≤ (N : ℝ≥0) * t := by gcongr
      _ = t * N := mul_comm _ _

lemma coe_tk (t : ℝ≥0) (N k : ℕ) : ((tk t N k : ℝ≥0) : ℝ) = k * (t : ℝ) / N := by
  simp [tk]

/-- The natural past σ-algebra. -/
abbrev past (B : ℝ≥0 → Ω → E d) (t : ℝ≥0) : MeasurableSpace Ω :=
  ⨆ r : Set.Iic t, MeasurableSpace.comap (B r.1) inferInstance

lemma measurable_B_past (B : ℝ≥0 → Ω → E d) (t r : ℝ≥0) (hr : r ≤ t) :
    Measurable[past B t] (B r) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun r : Set.Iic t => MeasurableSpace.comap (B r.1) inferInstance) ⟨r, hr⟩

lemma measurable_euler (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (B : ℝ≥0 → Ω → E d) (x : E d) (t : ℝ≥0) (N : ℕ) :
    ∀ k, k ≤ N → Measurable[past B t] (euler b σ B x t N k) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact measurable_const.add ((mat σ).continuous.measurable.comp
      (measurable_B_past B t 0 (by positivity)))
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have hB1 := measurable_B_past B t _ (tk_le t N (k + 1) hk)
    have hB0 := measurable_B_past B t _ (tk_le t N k (by omega))
    have hbm : Measurable b := hb.measurable
    have hσ : Measurable (mat σ) := (mat σ).continuous.measurable
    have h2 : Measurable[past B t] (fun ω => b (euler b σ B x t N k ω)) := hbm.comp h1
    have h3 : Measurable[past B t] (fun ω => ((t : ℝ) / N) • b (euler b σ B x t N k ω)) :=
      (continuous_const_smul ((t : ℝ) / N)).measurable.comp h2
    have h4 : Measurable[past B t] (fun ω => B (tk t N (k + 1)) ω - B (tk t N k) ω) :=
      hB1.sub hB0
    have h5 : Measurable[past B t] (fun ω => mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)) :=
      hσ.comp h4
    have h6 := (h1.add h3).add h5
    exact h6

lemma lip_cont (b : E d → E d) (L : ℝ) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖) :
    Continuous b := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero (fun _ => norm_nonneg _) (fun z => hb z y) ?_
  have : Tendsto (fun z : E d => L * ‖z - y‖) (𝓝 y) (𝓝 (L * ‖y - y‖)) :=
    (continuous_const.mul (continuous_norm.comp (continuous_id.sub continuous_const))).tendsto y
  simpa using this

/-- Error bound for the Euler scheme in terms of the modulus of continuity of the path. -/
lemma euler_error (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution b σ B X) (x : E d) (ω : Ω) (t : ℝ≥0) (N : ℕ) (hN : 0 < N) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖X x r.toNNReal ω - X x (tk t N k) ω‖ ≤ ε) :
    ∀ k, k ≤ N → ‖X x (tk t N k) ω - euler b σ B x t N k ω‖ ≤
      ε * ((1 + L * ((t : ℝ) / N)) ^ k - 1) := by
  obtain ⟨hXc, hXe⟩ := hX x ω
  have hbc : Continuous b := lip_cont b L hb
  have hgX : Continuous (fun s : ℝ => b (X x s.toNNReal ω)) :=
    hbc.comp (hXc.comp continuous_real_toNNReal)
  set h : ℝ := (t : ℝ) / N with hh
  have hh0 : 0 ≤ h := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : tk t N 0 = 0 := by simp [tk]
    have := hXe 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at this
    rw [h0, this]
    simp [euler]
  | succ k ih =>
    intro hk
    have hek := ih (by omega)
    set e := X x (tk t N k) ω - euler b σ B x t N k ω with he
    set Y := euler b σ B x t N k ω with hY
    have hτk : ((tk t N k : ℝ≥0) : ℝ) = k * t / N := coe_tk t N k
    have hτk1 : ((tk t N (k + 1) : ℝ≥0) : ℝ) = (k + 1) * t / N := by
      rw [coe_tk]; push_cast; ring
    have hlen : (k + 1 : ℝ) * t / N - k * t / N = h := by rw [hh]; field_simp; ring
    -- increment of X
    have hinc : X x (tk t N (k + 1)) ω - X x (tk t N k) ω =
        (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (X x r.toNNReal ω)) +
          mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω) := by
      have key := intervalIntegral.integral_interval_sub_left (μ := volume) (a := 0)
        (b := (k + 1 : ℝ) * t / N) (c := (k : ℝ) * t / N) (hgX.intervalIntegrable _ _)
        (hgX.intervalIntegrable _ _)
      rw [hXe (tk t N (k + 1)), hXe (tk t N k), hτk, hτk1, map_sub, ← key]
      abel
    have hconst : (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b Y) = h • b Y := by
      rw [intervalIntegral.integral_const, hlen]
    have heq : X x (tk t N (k + 1)) ω - euler b σ B x t N (k + 1) ω =
        e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (X x r.toNNReal ω) - b Y) := by
      rw [intervalIntegral.integral_sub (hgX.intervalIntegrable _ _) intervalIntegrable_const,
        hconst]
      have : X x (tk t N (k + 1)) ω = X x (tk t N k) ω +
          ((∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (X x r.toNNReal ω)) +
            mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)) := by rw [← hinc]; abel
      rw [this]
      simp only [euler, he, hY, hh]
      abel
    have hint : ‖∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (X x r.toNNReal ω) - b Y)‖
        ≤ L * (ε + ‖e‖) * |((k + 1 : ℝ) * t / N) - k * t / N| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      have hab : (k : ℝ) * t / N ≤ (k + 1) * t / N := by
        have : (k : ℝ) * t ≤ (k + 1) * t := by nlinarith [t.2]
        exact div_le_div_of_nonneg_right this hNr.le
      rw [Set.uIoc_of_le hab] at hr
      have hm := hmod r k (by omega) hr.1.le hr.2
      calc ‖b (X x r.toNNReal ω) - b Y‖ ≤ L * ‖X x r.toNNReal ω - Y‖ := hb _ _
        _ ≤ L * (ε + ‖e‖) := by
            gcongr
            calc ‖X x r.toNNReal ω - Y‖ = ‖(X x r.toNNReal ω - X x (tk t N k) ω) + e‖ := by
                  rw [he]; abel_nf
              _ ≤ ‖X x r.toNNReal ω - X x (tk t N k) ω‖ + ‖e‖ := norm_add_le _ _
              _ ≤ ε + ‖e‖ := by linarith
    rw [hlen, abs_of_nonneg hh0] at hint
    rw [heq]
    have hpow : (1 : ℝ) ≤ (1 + L * h) ^ k := one_le_pow₀ (by nlinarith)
    calc ‖e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (X x r.toNNReal ω) - b Y)‖
        ≤ ‖e‖ + L * (ε + ‖e‖) * h := (norm_add_le _ _).trans (by linarith)
      _ = (1 + L * h) * ‖e‖ + L * h * ε := by ring
      _ ≤ (1 + L * h) * (ε * ((1 + L * h) ^ k - 1)) + L * h * ε := by
          gcongr
      _ = ε * ((1 + L * h) ^ (k + 1) - 1) := by ring

/-- The Euler scheme converges pathwise to the solution. -/
lemma euler_tendsto (b : E d → E d) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution b σ B X) (x : E d) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun N : ℕ => euler b σ B x t N N ω) atTop (𝓝 (X x t ω)) := by
  obtain ⟨hXc, -⟩ := hX x ω
  have hc : ContinuousOn (fun s : ℝ => X x s.toNNReal ω) (Set.Icc 0 (t : ℝ)) :=
    (hXc.comp continuous_real_toNNReal).continuousOn
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff_le] at huc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set K := Real.exp (L * t) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  set ε := δ / (2 * K) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨η, hη, hηu⟩ := huc ε hε0
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((t : ℝ) / η)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hstep : (t : ℝ) / N ≤ η := by
    rw [div_le_iff₀ hNr]
    have : (t : ℝ) / η < N := lt_of_lt_of_le hN0 (by exact_mod_cast (by omega : N0 ≤ N))
    rw [div_lt_iff₀ hη] at this
    linarith
  have hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖X x r.toNNReal ω - X x (tk t N k) ω‖ ≤ ε := by
    intro r k hk h1 h2
    have hk0 : (0 : ℝ) ≤ k * t / N := by positivity
    have hk1 : (k + 1 : ℝ) * t / N ≤ t := by
      rw [div_le_iff₀ hNr]
      have : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
      nlinarith [t.2]
    have hτ : X x (tk t N k) ω = X x ((k * (t : ℝ) / N).toNNReal) ω := by
      congr 1; rw [← coe_tk, Real.toNNReal_coe]
    rw [hτ, ← dist_eq_norm]
    apply hηu
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨hk0, by linarith⟩
    · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      calc r - k * t / N ≤ (k + 1) * t / N - k * t / N := by linarith
        _ = (t : ℝ) / N := by field_simp; ring
        _ ≤ η := hstep
  have herr := euler_error b L hL hb σ B X hX x ω t N hNpos ε hε0.le hmod N le_rfl
  have htN : tk t N N = t := by
    unfold tk; field_simp
  rw [htN] at herr
  have hpow : (1 + L * ((t : ℝ) / N)) ^ N ≤ K := by
    calc (1 + L * ((t : ℝ) / N)) ^ N ≤ (Real.exp (L * ((t : ℝ) / N))) ^ N := by
          apply pow_le_pow_left₀
          · have : (0:ℝ) ≤ L * ((t : ℝ) / N) := by positivity
            linarith
          · linarith [Real.add_one_le_exp (L * ((t : ℝ) / N))]
      _ = K := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
  calc ‖X x t ω - euler b σ B x t N N ω‖ ≤ ε * ((1 + L * ((t : ℝ) / N)) ^ N - 1) := herr
    _ ≤ ε * K := by gcongr; linarith
    _ = δ / 2 := by rw [hε]; field_simp
    _ < δ := by linarith

/-- Adaptedness: `X^x_t` is measurable with respect to the natural past `σ(B_r : r ≤ t)`. -/
theorem solution_adapted (b : E d → E d) (K : ℝ≥0) (hb : LipschitzWith K b)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsSolution b σ B X) (x : E d) (t : ℝ≥0) :
    Measurable[past B t] (X x t) := by
  have hb' : ∀ y z, ‖b y - b z‖ ≤ (K : ℝ) * ‖y - z‖ := fun y z => hb.norm_sub_le y z
  letI : MeasurableSpace Ω := past B t
  refine measurable_of_tendsto_metrizable (f := fun N => euler b σ B x t N N) (g := X x t)
    (fun N => ?_) ?_
  · exact measurable_euler b hb.continuous σ B x t N N le_rfl
  · rw [tendsto_pi_nhds]
    intro ω
    exact euler_tendsto b K K.2 hb' σ B X hX x ω t

end GPhNGIDiffusion.OccupationCLT.AdaptedWork


open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.MK

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.AdaptedWork

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- Error bound for the Euler scheme in terms of the modulus of continuity of the path. -/
lemma euler_error1 (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (x : E d) (ω : Ω) (z : ℝ≥0 → E d)
    (hzc : Continuous z)
    (hze : ∀ t : ℝ≥0, z t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (B t ω)) (t : ℝ≥0) (N : ℕ) (hN : 0 < N) (ε : ℝ)
    (hε : 0 ≤ ε)
    (hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖z r.toNNReal - z (tk t N k)‖ ≤ ε) :
    ∀ k, k ≤ N → ‖z (tk t N k) - euler b σ B x t N k ω‖ ≤
      ε * ((1 + L * ((t : ℝ) / N)) ^ k - 1) := by
  have hXc := hzc
  have hXe := hze
  have hbc : Continuous b := lip_cont b L hb
  have hgX : Continuous (fun s : ℝ => b (z s.toNNReal)) :=
    hbc.comp (hXc.comp continuous_real_toNNReal)
  set h : ℝ := (t : ℝ) / N with hh
  have hh0 : 0 ≤ h := by positivity
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  intro k
  induction k with
  | zero =>
    intro _
    have h0 : tk t N 0 = 0 := by simp [tk]
    have := hXe 0
    simp only [NNReal.coe_zero, intervalIntegral.integral_same, add_zero] at this
    rw [h0, this]
    simp [euler]
  | succ k ih =>
    intro hk
    have hek := ih (by omega)
    set e := z (tk t N k) - euler b σ B x t N k ω with he
    set Y := euler b σ B x t N k ω with hY
    have hτk : ((tk t N k : ℝ≥0) : ℝ) = k * t / N := coe_tk t N k
    have hτk1 : ((tk t N (k + 1) : ℝ≥0) : ℝ) = (k + 1) * t / N := by
      rw [coe_tk]; push_cast; ring
    have hlen : (k + 1 : ℝ) * t / N - k * t / N = h := by rw [hh]; field_simp; ring
    -- increment of X
    have hinc : z (tk t N (k + 1)) - z (tk t N k) =
        (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (z r.toNNReal)) +
          mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω) := by
      have key := intervalIntegral.integral_interval_sub_left (μ := volume) (a := 0)
        (b := (k + 1 : ℝ) * t / N) (c := (k : ℝ) * t / N) (hgX.intervalIntegrable _ _)
        (hgX.intervalIntegrable _ _)
      rw [hXe (tk t N (k + 1)), hXe (tk t N k), hτk, hτk1, map_sub, ← key]
      abel
    have hconst : (∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b Y) = h • b Y := by
      rw [intervalIntegral.integral_const, hlen]
    have heq : z (tk t N (k + 1)) - euler b σ B x t N (k + 1) ω =
        e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (z r.toNNReal) - b Y) := by
      rw [intervalIntegral.integral_sub (hgX.intervalIntegrable _ _) intervalIntegrable_const,
        hconst]
      have : z (tk t N (k + 1)) = z (tk t N k) +
          ((∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), b (z r.toNNReal)) +
            mat σ (B (tk t N (k + 1)) ω - B (tk t N k) ω)) := by rw [← hinc]; abel
      rw [this]
      simp only [euler, he, hY, hh]
      abel
    have hint : ‖∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (z r.toNNReal) - b Y)‖
        ≤ L * (ε + ‖e‖) * |((k + 1 : ℝ) * t / N) - k * t / N| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro r hr
      have hab : (k : ℝ) * t / N ≤ (k + 1) * t / N := by
        have : (k : ℝ) * t ≤ (k + 1) * t := by nlinarith [t.2]
        exact div_le_div_of_nonneg_right this hNr.le
      rw [Set.uIoc_of_le hab] at hr
      have hm := hmod r k (by omega) hr.1.le hr.2
      calc ‖b (z r.toNNReal) - b Y‖ ≤ L * ‖z r.toNNReal - Y‖ := hb _ _
        _ ≤ L * (ε + ‖e‖) := by
            gcongr
            calc ‖z r.toNNReal - Y‖ = ‖(z r.toNNReal - z (tk t N k)) + e‖ := by
                  rw [he]; abel_nf
              _ ≤ ‖z r.toNNReal - z (tk t N k)‖ + ‖e‖ := norm_add_le _ _
              _ ≤ ε + ‖e‖ := by linarith
    rw [hlen, abs_of_nonneg hh0] at hint
    rw [heq]
    have hpow : (1 : ℝ) ≤ (1 + L * h) ^ k := one_le_pow₀ (by nlinarith)
    calc ‖e + ∫ r in ((k : ℝ) * t / N)..((k + 1) * t / N), (b (z r.toNNReal) - b Y)‖
        ≤ ‖e‖ + L * (ε + ‖e‖) * h := (norm_add_le _ _).trans (by linarith)
      _ = (1 + L * h) * ‖e‖ + L * h * ε := by ring
      _ ≤ (1 + L * h) * (ε * ((1 + L * h) ^ k - 1)) + L * h * ε := by
          gcongr
      _ = ε * ((1 + L * h) ^ (k + 1) - 1) := by ring

/-- The Euler scheme converges pathwise to the solution. -/
lemma euler_tendsto1 (b : E d → E d) (L : ℝ) (hL : 0 ≤ L)
    (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → E d) (x : E d) (ω : Ω) (z : ℝ≥0 → E d)
    (hzc : Continuous z)
    (hze : ∀ t : ℝ≥0, z t = x + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (B t ω)) (t : ℝ≥0) :
    Tendsto (fun N : ℕ => euler b σ B x t N N ω) atTop (𝓝 (z t)) := by
  have hXc := hzc
  have hc : ContinuousOn (fun s : ℝ => z s.toNNReal) (Set.Icc 0 (t : ℝ)) :=
    (hXc.comp continuous_real_toNNReal).continuousOn
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff_le] at huc
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set K := Real.exp (L * t) with hK
  have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
  set ε := δ / (2 * K) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨η, hη, hηu⟩ := huc ε hε0
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((t : ℝ) / η)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hstep : (t : ℝ) / N ≤ η := by
    rw [div_le_iff₀ hNr]
    have : (t : ℝ) / η < N := lt_of_lt_of_le hN0 (by exact_mod_cast (by omega : N0 ≤ N))
    rw [div_lt_iff₀ hη] at this
    linarith
  have hmod : ∀ r : ℝ, ∀ k : ℕ, k < N → (k : ℝ) * t / N ≤ r → r ≤ (k + 1) * t / N →
      ‖z r.toNNReal - z (tk t N k)‖ ≤ ε := by
    intro r k hk h1 h2
    have hk0 : (0 : ℝ) ≤ k * t / N := by positivity
    have hk1 : (k + 1 : ℝ) * t / N ≤ t := by
      rw [div_le_iff₀ hNr]
      have : (k + 1 : ℝ) ≤ N := by exact_mod_cast hk
      nlinarith [t.2]
    have hτ : z (tk t N k) = z ((k * (t : ℝ) / N).toNNReal) := by
      congr 1; rw [← coe_tk, Real.toNNReal_coe]
    rw [hτ, ← dist_eq_norm]
    apply hηu
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨hk0, by linarith⟩
    · rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      calc r - k * t / N ≤ (k + 1) * t / N - k * t / N := by linarith
        _ = (t : ℝ) / N := by field_simp; ring
        _ ≤ η := hstep
  have herr := euler_error1 b L hL hb σ B x ω z hzc hze t N hNpos ε hε0.le hmod N le_rfl
  have htN : tk t N N = t := by
    unfold tk; field_simp
  rw [htN] at herr
  have hpow : (1 + L * ((t : ℝ) / N)) ^ N ≤ K := by
    calc (1 + L * ((t : ℝ) / N)) ^ N ≤ (Real.exp (L * ((t : ℝ) / N))) ^ N := by
          apply pow_le_pow_left₀
          · have : (0:ℝ) ≤ L * ((t : ℝ) / N) := by positivity
            linarith
          · linarith [Real.add_one_le_exp (L * ((t : ℝ) / N))]
      _ = K := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_sub_rev]
  calc ‖z t - euler b σ B x t N N ω‖ ≤ ε * ((1 + L * ((t : ℝ) / N)) ^ N - 1) := herr
    _ ≤ ε * K := by gcongr; linarith
    _ = δ / 2 := by rw [hε]; field_simp
    _ < δ := by linarith


/-! ### The solution map on path space -/

abbrev Path (d : ℕ) := ℝ≥0 → E d

/-- Evaluation process on `E d × Path d`. -/
def evB : ℝ≥0 → E d × Path d → E d := fun t p => p.2 t

lemma measurable_evB (t : ℝ≥0) : Measurable (evB (d := d) t) :=
  (measurable_pi_apply t).comp measurable_snd

lemma measurable_euler_joint (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ≥0) (N : ℕ) : ∀ k, Measurable (fun p : E d × Path d => euler b σ evB p.1 s N k p) := by
  intro k
  induction k with
  | zero =>
    show Measurable (fun p : E d × Path d => p.1 + mat σ (evB 0 p))
    exact measurable_fst.add ((mat σ).continuous.measurable.comp (measurable_evB 0))
  | succ k ih =>
    show Measurable (fun p : E d × Path d => euler b σ evB p.1 s N k p +
      ((s : ℝ) / N) • b (euler b σ evB p.1 s N k p) +
      mat σ (evB (tk s N (k + 1)) p - evB (tk s N k) p))
    exact (ih.add ((continuous_const_smul ((s : ℝ) / N)).measurable.comp
      (hb.measurable.comp ih))).add ((mat σ).continuous.measurable.comp
      ((measurable_evB _).sub (measurable_evB _)))

/-- The solution map `Φ_s(y, w)`: the limit of the Euler schemes driven by the path `w`. -/
noncomputable def Phi (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (s : ℝ≥0)
    (p : E d × Path d) : E d :=
  limUnder atTop (fun N : ℕ => euler b σ evB p.1 s N N p)

lemma measurable_Phi (b : E d → E d) (hb : Continuous b) (σ : Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ≥0) : Measurable (Phi b σ s) :=
  (StronglyMeasurable.limUnder (l := atTop) (fun N =>
    (measurable_euler_joint b hb σ s N N).stronglyMeasurable)).measurable

lemma Phi_eq (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hb : ∀ y z, ‖b y - b z‖ ≤ L * ‖y - z‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (y : E d) (w : Path d) (z : ℝ≥0 → E d) (hzc : Continuous z)
    (hze : ∀ t : ℝ≥0, z t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (w t))
    (s : ℝ≥0) : Phi b σ s (y, w) = z s :=
  (euler_tendsto1 b L hL hb σ evB y (y, w) z hzc hze s).limUnder_eq

end GPhNGIDiffusion.OccupationCLT.MK


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- Picard iterates for `u t = y + ∫₀ᵗ b(u s + F s) ds`. -/
noncomputable def pic (b : E d → E d) (F : ℝ → E d) (y : E d) : ℕ → ℝ → E d
  | 0 => fun _ => y
  | k + 1 => fun t => y + ∫ s in (0:ℝ)..t, b (pic b F y k s + F s)

lemma pic_cont (b : E d → E d) (hb : Continuous b) (F : ℝ → E d) (hF : Continuous F) (y : E d) :
    ∀ k, Continuous (pic b F y k) := by
  intro k
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (fun a c => (hb.comp (ih.add hF)).intervalIntegrable a c) 0)

lemma pic_diff (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (F : ℝ → E d) (hF : Continuous F) (y : E d) (n M₀ : ℝ)
    (hM : ∀ s ∈ Icc 0 n, ‖b (y + F s)‖ ≤ M₀) :
    ∀ k : ℕ, ∀ t ∈ Icc 0 n,
      ‖pic b F y (k + 1) t - pic b F y k t‖ ≤ M₀ * L ^ k * t ^ (k + 1) / (k + 1).factorial := by
  have hb : Continuous b := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hbL u v).continuous
  have hpc := pic_cont b hb F hF y
  intro k
  induction k with
  | zero =>
    intro t ht
    simp only [pic, add_sub_cancel_left, pow_zero, mul_one, zero_add, pow_one,
      Nat.factorial_one, Nat.cast_one, div_one]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
      (f := fun s => b (y + F s)) (C := M₀) (fun s hs => by
        rw [uIoc_of_le ht.1] at hs
        exact hM s ⟨hs.1.le, hs.2.trans ht.2⟩)
    rwa [sub_zero, abs_of_nonneg ht.1] at this
  | succ k ih =>
    intro t ht
    have e : pic b F y (k + 1 + 1) t - pic b F y (k + 1) t =
        ∫ s in (0:ℝ)..t, (b (pic b F y (k + 1) s + F s) - b (pic b F y k s + F s)) := by
      have i1 : IntervalIntegrable (fun s => b (pic b F y (k + 1) s + F s)) volume 0 t :=
        (hb.comp ((hpc (k + 1)).add hF)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun s => b (pic b F y k s + F s)) volume 0 t :=
        (hb.comp ((hpc k).add hF)).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub i1 i2]
      show (y + ∫ s in (0:ℝ)..t, b (pic b F y (k + 1) s + F s)) -
        (y + ∫ s in (0:ℝ)..t, b (pic b F y k s + F s)) = _
      abel
    rw [e]
    have hbound : ∀ s ∈ Ioc (0:ℝ) t,
        ‖b (pic b F y (k + 1) s + F s) - b (pic b F y k s + F s)‖ ≤
          L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial) := by
      intro s hs
      refine (hbL _ _).trans ?_
      rw [add_sub_add_right_eq_sub]
      exact mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le, hs.2.trans ht.2⟩) hL
    have hgi : IntervalIntegrable
        (fun s : ℝ => L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial)) volume 0 t :=
      (continuous_const.mul ((continuous_const.mul (continuous_pow (k + 1))).div_const
        _)).intervalIntegrable 0 t
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) ht.1
      (Eventually.of_forall fun s hs => hbound s hs) hgi
    refine h1.trans (le_of_eq ?_)
    have e2 : ∫ s in (0:ℝ)..t, L * (M₀ * L ^ k * s ^ (k + 1) / (k + 1).factorial) =
        L * M₀ * L ^ k / (k + 1).factorial * ∫ s in (0:ℝ)..t, s ^ (k + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext s; ring
    rw [e2, integral_pow]
    have hf : ((k + 1 + 1).factorial : ℝ) = (k + 2) * (k + 1).factorial := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hf]
    have : ((k + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring

/-- Existence of a global solution of `u t = y + ∫₀ᵗ b(u s + F s) ds` on `[0, ∞)`. -/
lemma exists_fixed (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (F : ℝ → E d) (hF : Continuous F) (y : E d) :
    ∃ u : ℝ → E d, (∀ n : ℝ, ContinuousOn u (Icc 0 n)) ∧
      ∀ t : ℝ, 0 ≤ t → u t = y + ∫ s in (0:ℝ)..t, b (u s + F s) := by
  have hb : Continuous b := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hbL u v).continuous
  have hpc := pic_cont b hb F hF y
  -- uniform bounds on `[0, n]`
  have key : ∀ n : ℝ, 0 ≤ n → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ t ∈ Icc 0 n, ∃ v : E d, Tendsto (fun k => pic b F y k t) atTop (𝓝 v) ∧
        ∀ k, dist (pic b F y k t) v ≤ δ k := by
    intro n hn
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := (0:ℝ)) (b := n)).exists_bound_of_continuousOn
      ((hb.comp (continuous_const.add hF)).continuousOn)
    set M₀ := max M₁ 0 with hM₀
    have hM : ∀ s ∈ Icc 0 n, ‖b (y + F s)‖ ≤ M₀ := fun s hs => (hM₁ s hs).trans (le_max_left _ _)
    have hM0 : 0 ≤ M₀ := le_max_right _ _
    set D : ℕ → ℝ := fun k => M₀ * n * ((L * n) ^ k / k.factorial) with hD
    have hDs : Summable D := (Real.summable_pow_div_factorial (L * n)).mul_left (M₀ * n)
    have hstep : ∀ t ∈ Icc 0 n, ∀ k, dist (pic b F y k t) (pic b F y (k + 1) t) ≤ D k := by
      intro t ht k
      rw [dist_comm, dist_eq_norm]
      refine (pic_diff b L hL hbL F hF y n M₀ hM k t ht).trans ?_
      simp only [hD]
      have h1 : t ^ (k + 1) ≤ n ^ (k + 1) := pow_le_pow_left₀ ht.1 ht.2 _
      have h2 : (k.factorial : ℝ) ≤ (k + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
      have h3 : (0:ℝ) < k.factorial := by positivity
      rw [mul_pow, div_le_iff₀ (by positivity)]
      calc M₀ * L ^ k * t ^ (k + 1) ≤ M₀ * L ^ k * n ^ (k + 1) := by
            apply mul_le_mul_of_nonneg_left h1; positivity
        _ = M₀ * n * (L ^ k * n ^ k / k.factorial) * k.factorial := by
            field_simp; ring
        _ ≤ M₀ * n * (L ^ k * n ^ k / k.factorial) * (k + 1).factorial := by
            apply mul_le_mul_of_nonneg_left h2; positivity
    refine ⟨fun k => ∑' m, D (k + m), ?_, fun t ht => ?_⟩
    · have := tendsto_sum_nat_add D
      simpa only [add_comm] using this
    · have hc : CauchySeq (fun k => pic b F y k t) := cauchySeq_of_dist_le_of_summable D (hstep t ht) hDs
      obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨v, hv, fun k => dist_le_tsum_of_dist_le_of_tendsto D (hstep t ht) hDs hv k⟩
  -- the limit
  have hlim : ∀ t : ℝ, 0 ≤ t → Tendsto (fun k => pic b F y k t) atTop
      (𝓝 (limUnder atTop (fun k => pic b F y k t))) := by
    intro t ht
    obtain ⟨δ, -, hδ⟩ := key t ht
    obtain ⟨v, hv, -⟩ := hδ t ⟨ht, le_rfl⟩
    exact tendsto_nhds_limUnder ⟨v, hv⟩
  set u : ℝ → E d := fun t => limUnder atTop (fun k => pic b F y k t) with hu
  have hunif : ∀ n : ℝ, 0 ≤ n → ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ t ∈ Icc 0 n, ∀ k, dist (pic b F y k t) (u t) ≤ δ k := by
    intro n hn
    obtain ⟨δ, hδ0, hδ⟩ := key n hn
    refine ⟨δ, hδ0, fun t ht k => ?_⟩
    obtain ⟨v, hv, hvk⟩ := hδ t ht
    have : u t = v := tendsto_nhds_unique (hlim t ht.1) hv
    rw [this]; exact hvk k
  have hcont : ∀ n : ℝ, ContinuousOn u (Icc 0 n) := by
    intro n
    rcases lt_or_ge n 0 with hn | hn
    · rw [Icc_eq_empty (by linarith)]; exact continuousOn_empty _
    obtain ⟨δ, hδ0, hδ⟩ := hunif n hn
    have hU : TendstoUniformlyOn (fun k => pic b F y k) u atTop (Icc 0 n) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [(tendsto_order.1 hδ0).2 ε hε] with k hk t ht
      rw [dist_comm]; exact lt_of_le_of_lt (hδ t ht k) hk
    exact hU.continuousOn (Frequently.of_forall fun k => (hpc k).continuousOn)
  refine ⟨u, hcont, fun t ht => ?_⟩
  obtain ⟨δ, hδ0, hδ⟩ := hunif t ht
  have hA : Tendsto (fun k => pic b F y (k + 1) t) atTop (𝓝 (u t)) :=
    (hlim t ht).comp (tendsto_add_atTop_nat 1)
  have hint_u : IntervalIntegrable (fun s => b (u s + F s)) volume 0 t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le ht]
    exact hb.comp_continuousOn ((hcont t).add hF.continuousOn)
  have hB : Tendsto (fun k => pic b F y (k + 1) t) atTop
      (𝓝 (y + ∫ s in (0:ℝ)..t, b (u s + F s))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ k, ‖pic b F y (k + 1) t - (y + ∫ s in (0:ℝ)..t, b (u s + F s))‖ ≤
        L * δ k * t := by
      intro k
      have e : pic b F y (k + 1) t - (y + ∫ s in (0:ℝ)..t, b (u s + F s)) =
          ∫ s in (0:ℝ)..t, (b (pic b F y k s + F s) - b (u s + F s)) := by
        have i1 : IntervalIntegrable (fun s => b (pic b F y k s + F s)) volume 0 t :=
          (hb.comp ((hpc k).add hF)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub i1 hint_u]
        show (y + ∫ s in (0:ℝ)..t, b (pic b F y k s + F s)) - _ = _
        abel
      rw [e]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t)
        (f := fun s => b (pic b F y k s + F s) - b (u s + F s)) (C := L * δ k) (fun s hs => by
          rw [uIoc_of_le ht] at hs
          refine (hbL _ _).trans ?_
          rw [add_sub_add_right_eq_sub, ← dist_eq_norm]
          exact mul_le_mul_of_nonneg_left (hδ s ⟨hs.1.le, hs.2⟩ k) hL)
      rwa [sub_zero, abs_of_nonneg ht] at this
    refine squeeze_zero (fun k => norm_nonneg _) hle ?_
    have := (hδ0.const_mul L).mul_const t
    simpa using this
  exact tendsto_nhds_unique hA hB

/-- Global existence of a continuous solution of `z t = y + ∫₀ᵗ b(z s) ds + σ w t` for every
continuous driving path `w`. -/
theorem exists_sol (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (w : ℝ≥0 → E d) (hw : Continuous w) (y : E d) :
    ∃ z : ℝ≥0 → E d, Continuous z ∧
      ∀ t : ℝ≥0, z t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (w t) := by
  set F : ℝ → E d := fun s => mat σ (w s.toNNReal) with hF
  have hFc : Continuous F := (mat σ).continuous.comp (hw.comp continuous_real_toNNReal)
  obtain ⟨u, hu, hue⟩ := exists_fixed b L hL hbL F hFc y
  refine ⟨fun t => u t + mat σ (w t), ?_, fun t => ?_⟩
  · refine Continuous.add ?_ ((mat σ).continuous.comp hw)
    rw [continuous_iff_continuousAt]
    intro t₀
    have h1 : ContinuousOn (fun t : ℝ≥0 => u t) (Iic (t₀ + 1)) := by
      refine (hu ((t₀ : ℝ) + 1)).comp NNReal.continuous_coe.continuousOn ?_
      intro t ht
      exact ⟨t.2, by have : t ≤ t₀ + 1 := ht; exact_mod_cast this⟩
    exact h1.continuousAt (Iic_mem_nhds (lt_add_one t₀))
  · simp only
    rw [hue t t.2]
    congr 2
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    have hs0 : 0 ≤ s := by rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs; exact hs.1
    simp only [hF, Real.coe_toNNReal _ hs0]

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.MN

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.AdaptedWork
  GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ}

/-- The Euler scheme up to time `T` only sees the path on `[0, T]`. -/
lemma euler_local (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (y : E d) (T : ℝ≥0) (N : ℕ)
    (p q : Path d) (h : ∀ t ≤ T, p t = q t) :
    ∀ k ≤ N, euler b σ evB y T N k (y, p) = euler b σ evB y T N k (y, q) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [euler, evB]
    rw [h 0 (by positivity)]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    simp only [euler, evB] at ih' ⊢
    rw [ih', h _ (tk_le T N (k + 1) hk), h _ (tk_le T N k (by omega))]

lemma Phi_local (b : E d → E d) (σ : Matrix (Fin d) (Fin d) ℝ) (y : E d) (T : ℝ≥0)
    (p q : Path d) (h : ∀ t ≤ T, p t = q t) : Phi b σ T (y, p) = Phi b σ T (y, q) := by
  unfold Phi
  congr 1
  funext N
  exact euler_local b σ y T N p q h N le_rfl

/-- For a continuous driving path, `Phi` is the solution map. -/
lemma Phi_spec (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (p : Path d) (hp : Continuous p) (y : E d) :
    ∃ z : ℝ≥0 → E d, Continuous z ∧
      (∀ t : ℝ≥0, z t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z s.toNNReal)) + mat σ (p t)) ∧
      ∀ s, Phi b σ s (y, p) = z s := by
  obtain ⟨z, hz, hze⟩ := exists_sol b L hL hbL σ p hp y
  exact ⟨z, hz, hze, fun s => Phi_eq b L hL hbL σ y p z hz hze s⟩

/-- Grönwall perturbation estimate for two driving paths. -/
lemma pert (b : E d → E d) (L : ℝ) (hL : 0 ≤ L) (hbL : ∀ u v, ‖b u - b v‖ ≤ L * ‖u - v‖)
    (σ : Matrix (Fin d) (Fin d) ℝ) (p q : Path d) (y : E d) (S : ℝ)
    (z₁ z₂ : ℝ≥0 → E d) (hz₁ : Continuous z₁) (hz₂ : Continuous z₂)
    (he₁ : ∀ t : ℝ≥0, z₁ t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z₁ s.toNNReal)) + mat σ (p t))
    (he₂ : ∀ t : ℝ≥0, z₂ t = y + (∫ s in (0 : ℝ)..(t : ℝ), b (z₂ s.toNNReal)) + mat σ (q t))
    (hS : ∀ t, ‖p t - q t‖ ≤ S) (T : ℝ≥0) :
    ‖z₁ T - z₂ T - mat σ (p T - q T)‖ ≤ L * T * (‖mat σ‖ * S * Real.exp (L * T)) := by
  have hb : Continuous b := (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun u v => by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL]; exact hbL u v).continuous
  have hS0 : 0 ≤ S := le_trans (norm_nonneg _) (hS 0)
  set u : ℝ → ℝ := fun s => ‖z₁ s.toNNReal - z₂ s.toNNReal‖ with hu
  have hc₁ : Continuous fun s : ℝ => z₁ s.toNNReal := hz₁.comp continuous_real_toNNReal
  have hc₂ : Continuous fun s : ℝ => z₂ s.toNNReal := hz₂.comp continuous_real_toNNReal
  have huc : Continuous u := continuous_norm.comp (hc₁.sub hc₂)
  have hdiff : ∀ s : ℝ, 0 ≤ s → z₁ s.toNNReal - z₂ s.toNNReal - mat σ (p s.toNNReal - q s.toNNReal) =
      ∫ r in (0 : ℝ)..s, (b (z₁ r.toNNReal) - b (z₂ r.toNNReal)) := by
    intro s hs
    have h1 := he₁ s.toNNReal
    have h2 := he₂ s.toNNReal
    rw [Real.coe_toNNReal s hs] at h1 h2
    have i1 : IntervalIntegrable (fun r : ℝ => b (z₁ r.toNNReal)) volume 0 s :=
      (hb.comp hc₁).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun r : ℝ => b (z₂ r.toNNReal)) volume 0 s :=
      (hb.comp hc₂).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub i1 i2, map_sub]
    rw [h1, h2]
    abel
  have hint : ∀ s : ℝ, 0 ≤ s → ‖∫ r in (0 : ℝ)..s, (b (z₁ r.toNNReal) - b (z₂ r.toNNReal))‖ ≤
      L * ∫ r in (0 : ℝ)..s, u r := by
    intro s hs
    refine (intervalIntegral.norm_integral_le_integral_norm hs).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hs
      ((continuous_norm.comp ((hb.comp hc₁).sub (hb.comp hc₂))).intervalIntegrable _ _)
      ((continuous_const.mul huc).intervalIntegrable _ _) fun r _ => hbL _ _
  have hσ : ∀ t : ℝ≥0, ‖mat σ (p t - q t)‖ ≤ ‖mat σ‖ * S := fun t =>
    ((mat σ).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hS t) (norm_nonneg _))
  have hgr : ∀ s : ℝ, 0 ≤ s → u s ≤ ‖mat σ‖ * S * Real.exp (L * s) := by
    intro s hs
    refine IM4.gronwall_int (α := fun _ => ‖mat σ‖ * S) hL huc (fun _ _ _ _ _ => le_rfl) ?_ s hs
    intro r hr
    have e : z₁ r.toNNReal - z₂ r.toNNReal = mat σ (p r.toNNReal - q r.toNNReal) +
        ∫ v in (0 : ℝ)..r, (b (z₁ v.toNNReal) - b (z₂ v.toNNReal)) := by
      rw [← hdiff r hr]; abel
    show ‖z₁ r.toNNReal - z₂ r.toNNReal‖ ≤ _
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add (hσ _) (hint r hr))
  have hT := hdiff T T.2
  rw [Real.toNNReal_coe] at hT
  rw [hT]
  refine (hint T T.2).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hL
  have hmono : ∀ r ∈ Icc (0:ℝ) T, u r ≤ ‖mat σ‖ * S * Real.exp (L * T) := by
    intro r hr
    refine (hgr r hr.1).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hr.2 hL)
  calc ∫ r in (0:ℝ)..T, u r ≤ ∫ r in (0:ℝ)..T, ‖mat σ‖ * S * Real.exp (L * T) :=
        intervalIntegral.integral_mono_on T.2 (huc.intervalIntegrable _ _)
          intervalIntegrable_const hmono
    _ = T * (‖mat σ‖ * S * Real.exp (L * T)) := by simp; ring

/-- A Lipschitz perturbation of a linear isomorphism is a bi-Lipschitz bijection. -/
lemma bilip (A : E d ≃L[ℝ] E d) (ψ : E d → E d) (ε : ℝ) (hε0 : 0 ≤ ε)
    (hε : ε * ‖(A.symm : E d →L[ℝ] E d)‖ ≤ 1 / 2)
    (hψ : ∀ z z', ‖ψ z - ψ z' - A (z - z')‖ ≤ ε * ‖z - z'‖) :
    (∀ z z', ‖ψ z - ψ z'‖ ≤ (‖(A : E d →L[ℝ] E d)‖ + ε) * ‖z - z'‖) ∧
    (∀ z z', ‖z - z'‖ ≤ 2 * ‖(A.symm : E d →L[ℝ] E d)‖ * ‖ψ z - ψ z'‖) ∧
    Function.Surjective ψ := by
  set κ := ‖(A.symm : E d →L[ℝ] E d)‖ with hκ
  have hκ0 : 0 ≤ κ := norm_nonneg _
  refine ⟨fun z z' => ?_, fun z z' => ?_, fun y => ?_⟩
  · have h1 : ‖A (z - z')‖ ≤ ‖(A : E d →L[ℝ] E d)‖ * ‖z - z'‖ :=
      (A : E d →L[ℝ] E d).le_opNorm _
    calc ‖ψ z - ψ z'‖ = ‖(ψ z - ψ z' - A (z - z')) + A (z - z')‖ := by abel_nf
      _ ≤ ε * ‖z - z'‖ + ‖(A : E d →L[ℝ] E d)‖ * ‖z - z'‖ :=
          (norm_add_le _ _).trans (add_le_add (hψ z z') h1)
      _ = (‖(A : E d →L[ℝ] E d)‖ + ε) * ‖z - z'‖ := by ring
  · have h1 : ‖z - z'‖ ≤ κ * ‖A (z - z')‖ := by
      have := (A.symm : E d →L[ℝ] E d).le_opNorm (A (z - z'))
      simpa using this
    have h2 : ‖A (z - z')‖ ≤ ‖ψ z - ψ z'‖ + ε * ‖z - z'‖ := by
      have : A (z - z') = (ψ z - ψ z') - (ψ z - ψ z' - A (z - z')) := by abel
      rw [this]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (hψ z z'))
    have h3 : ‖z - z'‖ ≤ κ * ‖ψ z - ψ z'‖ + 1 / 2 * ‖z - z'‖ := by
      calc ‖z - z'‖ ≤ κ * (‖ψ z - ψ z'‖ + ε * ‖z - z'‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hκ0)
        _ = κ * ‖ψ z - ψ z'‖ + ε * κ * ‖z - z'‖ := by ring
        _ ≤ κ * ‖ψ z - ψ z'‖ + 1 / 2 * ‖z - z'‖ := by
            gcongr
    linarith
  · -- contraction `Φ z = z − A⁻¹ (ψ z − y)`
    set Φ : E d → E d := fun z => z - A.symm (ψ z - y) with hΦ
    have hcon : ContractingWith (1 / 2 : ℝ≥0) Φ := by
      refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun z z' => ?_⟩
      rw [dist_eq_norm, dist_eq_norm]
      have e : Φ z - Φ z' = -(A.symm (ψ z - ψ z' - A (z - z'))) := by
        simp only [hΦ, map_sub, ContinuousLinearEquiv.symm_apply_apply]; abel
      rw [e, norm_neg]
      calc ‖A.symm (ψ z - ψ z' - A (z - z'))‖ ≤ κ * ‖ψ z - ψ z' - A (z - z')‖ :=
            (A.symm : E d →L[ℝ] E d).le_opNorm _
        _ ≤ κ * (ε * ‖z - z'‖) := mul_le_mul_of_nonneg_left (hψ z z') hκ0
        _ ≤ ((1 / 2 : ℝ≥0) : ℝ) * ‖z - z'‖ := by
            push_cast
            nlinarith [norm_nonneg (z - z')]
    have hfix := ContractingWith.fixedPoint_isFixedPt (f := Φ) hcon
    set z₀ := ContractingWith.fixedPoint Φ hcon
    refine ⟨z₀, ?_⟩
    have : A.symm (ψ z₀ - y) = 0 := by
      have h := hfix
      unfold Function.IsFixedPt at h
      simp only [hΦ] at h
      have := congrArg (fun v => z₀ - v) h
      simpa using this
    have := congrArg A this
    simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero] at this
    exact sub_eq_zero.1 this

/-- Lipschitz maps of `ℝᵈ` scale Lebesgue measure by at most `K^d`. -/
lemma vol_image_le (f : E d → E d) (K : ℝ≥0) (hf : LipschitzWith K f) (s : Set (E d)) :
    volume (f '' s) ≤ (K : ℝ≥0∞) ^ d * volume s := by
  have h := Measure.isAddLeftInvariant_eq_smul (volume : Measure (E d)) (μH[(d : ℝ)])
  have hH := hf.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d) s
  rw [ENNReal.rpow_natCast] at hH
  rw [h]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc _ ≤ ((volume.addHaarScalarFactor μH[(d : ℝ)] : ℝ≥0) : ℝ≥0∞) *
        ((K : ℝ≥0∞) ^ d * μH[(d : ℝ)] s) := by gcongr
    _ = _ := by ring

open Matrix in
/-- Uniform ellipticity makes `σ` invertible. -/
lemma sigma_equiv (M : Model d) : ∃ A : E d ≃L[ℝ] E d, ∀ v, A v = mat M.σ v := by
  obtain ⟨c, hc, hell⟩ := M.elliptic
  have hinj : Function.Injective (M.σᵀ).mulVec := by
    intro ξ η h
    have h0 : (M.σᵀ).mulVec (ξ - η) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    have := hell (ξ - η)
    have e : (ξ - η) ⬝ᵥ ((M.σ * M.σᵀ) *ᵥ (ξ - η)) =
        ((M.σᵀ) *ᵥ (ξ - η)) ⬝ᵥ ((M.σᵀ) *ᵥ (ξ - η)) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [e, h0, dotProduct_zero] at this
    have hpos : 0 ≤ (ξ - η) ⬝ᵥ (ξ - η) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hz : (ξ - η) ⬝ᵥ (ξ - η) = 0 := by nlinarith
    exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 hz)
  have hu : IsUnit M.σ := (Matrix.isUnit_transpose M.σ).1 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  have h1 : M.σ * M.σ⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  have h2 : M.σ⁻¹ * M.σ = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hu)
  refine ⟨ContinuousLinearEquiv.equivOfInverse (mat M.σ) (mat M.σ⁻¹) (fun v => ?_)
    (fun v => ?_), fun v => rfl⟩
  · have := congrArg (fun A => (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) v) h2
    simpa [map_mul] using this
  · have := congrArg (fun A => (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) v) h1
    simpa [map_mul] using this

end GPhNGIDiffusion.OccupationCLT.MN


open MeasureTheory Filter Topology
open scoped NNReal

namespace GPhNGIDiffusion.OccupationCLT.MK

open GPhNGIDiffusion.OccupationCLT

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma g_lip (M : Model d) : ∀ y z, ‖M.g y - M.g z‖ ≤ M.Cop * ‖y - z‖ := by
  intro y z
  have h := (drift_lipschitz M).1.norm_sub_le y z
  have hc : ((M.Cop.toNNReal : ℝ≥0) : ℝ) = M.Cop := Real.coe_toNNReal _ (by
    unfold Model.Cop; positivity)
  rw [hc] at h; exact h

lemma Cop_nonneg' (M : Model d) : 0 ≤ M.Cop := by unfold Model.Cop; positivity

/-- The path of `B` at `ω`. -/
def pathOf (B : ℝ≥0 → Ω → E d) (ω : Ω) : Path d := fun r => B r ω

/-- The shifted increment path `r ↦ B_{t+r} − B_t`. -/
def shiftPath (B : ℝ≥0 → Ω → E d) (t : ℝ≥0) (ω : Ω) : Path d := fun r => B (t + r) ω - B t ω

lemma Phi_flow (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (y : E d) (s : ℝ≥0) (ω : Ω) :
    Phi M.g M.σ s (y, pathOf B ω) = X y s ω :=
  Phi_eq M.g M.Cop (Cop_nonneg' M) (g_lip M) M.σ y (pathOf B ω) (fun r => X y r ω)
    (hsol y ω).1 (fun t => (hsol y ω).2 t) s

lemma shift_eq (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (x : E d) (t : ℝ≥0) (ω : Ω) (r : ℝ≥0) :
    X x (t + r) ω = X x t ω + (∫ u in (0 : ℝ)..(r : ℝ), M.g (X x (t + u.toNNReal) ω)) +
      mat M.σ (shiftPath B t ω r) := by
  obtain ⟨hc, he⟩ := hsol x ω
  have hgX : Continuous (fun u : ℝ => M.g (X x u.toNNReal ω)) :=
    (AdaptedWork.lip_cont M.g M.Cop (g_lip M)).comp (hc.comp continuous_real_toNNReal)
  have key := intervalIntegral.integral_interval_sub_left (μ := volume) (a := 0)
    (b := ((t + r : ℝ≥0) : ℝ)) (c := (t : ℝ)) (hgX.intervalIntegrable _ _)
    (hgX.intervalIntegrable _ _)
  have hcv : (∫ u in (0 : ℝ)..(r : ℝ), M.g (X x (t + u.toNNReal) ω)) =
      ∫ u in (t : ℝ)..((t + r : ℝ≥0) : ℝ), M.g (X x u.toNNReal ω) := by
    have h1 : (∫ u in (0 : ℝ)..(r : ℝ), M.g (X x (t + u.toNNReal) ω)) =
        ∫ u in (0 : ℝ)..(r : ℝ), M.g (X x ((t : ℝ) + u).toNNReal ω) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hu0 : 0 ≤ u := by
        rw [Set.uIcc_of_le (NNReal.coe_nonneg r)] at hu; exact hu.1
      congr 2
      show t + u.toNNReal = ((t : ℝ) + u).toNNReal
      apply NNReal.coe_injective
      rw [NNReal.coe_add, Real.coe_toNNReal _ hu0]
      exact (Real.coe_toNNReal _ (add_nonneg (NNReal.coe_nonneg t) hu0)).symm
    rw [h1, intervalIntegral.integral_comp_add_left (fun u => M.g (X x u.toNNReal ω)) (t : ℝ)]
    simp
  rw [hcv, he (t + r), he t, shiftPath, map_sub, ← key]
  abel

lemma Phi_shift (M : Model d) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hsol : IsSolution M.g M.σ B X) (x : E d) (t s : ℝ≥0) (ω : Ω) :
    Phi M.g M.σ s (X x t ω, shiftPath B t ω) = X x (t + s) ω := by
  refine Phi_eq M.g M.Cop (Cop_nonneg' M) (g_lip M) M.σ (X x t ω) (shiftPath B t ω)
    (fun r => X x (t + r) ω) ?_ (fun r => shift_eq M B X hsol x t ω r) s
  exact (hsol x ω).1.comp (continuous_const.add continuous_id)

end GPhNGIDiffusion.OccupationCLT.MK


open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.BS

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ}

/-- Lipschitz dependence on the data. -/
lemma lip_dep (M : Model d) (σ : Matrix (Fin d) (Fin d) ℝ) (x u : E d)
    (w p : ℝ≥0 → E d) (δ : ℝ) (y y₂ : ℝ≥0 → E d)
    (hyc : Continuous y)
    (hye : ∀ t : ℝ≥0, y t = x + (∫ s in (0:ℝ)..(t:ℝ), M.g (y s.toNNReal)) + mat σ (w t))
    (hy₂c : Continuous y₂)
    (hy₂e : ∀ t : ℝ≥0, y₂ t = (x + δ • u) + (∫ s in (0:ℝ)..(t:ℝ), M.g (y₂ s.toNNReal)) +
      mat σ (w t + δ • p t))
    (S : ℝ) (hpS : ∀ s, ‖p s‖ ≤ S) (t : ℝ≥0) :
    ‖y₂ t - y t‖ ≤ |δ| * (‖u‖ + ‖mat σ‖ * S) * Real.exp (M.Cop * t) := by
  have hL := IM4.Cop_nonneg M
  have hgc := g_cont M
  have hgl := MK.g_lip M
  have cy : Continuous (fun s : ℝ => y s.toNNReal) := hyc.comp continuous_real_toNNReal
  have cy₂ : Continuous (fun s : ℝ => y₂ s.toNNReal) := hy₂c.comp continuous_real_toNNReal
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hpS 0)
  have hineq : ∀ r : ℝ, 0 ≤ r → ‖y₂ r.toNNReal - y r.toNNReal‖ ≤
      |δ| * (‖u‖ + ‖mat σ‖ * S) + M.Cop * ∫ s in (0:ℝ)..r, ‖y₂ s.toNNReal - y s.toNNReal‖ := by
    intro r hr
    have h1 := hy₂e r.toNNReal
    have h2 := hye r.toNNReal
    rw [Real.coe_toNNReal _ hr] at h1 h2
    have i1 : IntervalIntegrable (fun s => M.g (y₂ s.toNNReal)) volume 0 r :=
      (hgc.comp cy₂).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun s => M.g (y s.toNNReal)) volume 0 r :=
      (hgc.comp cy).intervalIntegrable _ _
    have e : y₂ r.toNNReal - y r.toNNReal = δ • u + δ • mat σ (p r.toNNReal) +
        ∫ s in (0:ℝ)..r, (M.g (y₂ s.toNNReal) - M.g (y s.toNNReal)) := by
      rw [h1, h2, intervalIntegral.integral_sub i1 i2]
      simp only [map_add, map_smul]
      abel
    rw [e]
    have hI : ‖∫ s in (0:ℝ)..r, (M.g (y₂ s.toNNReal) - M.g (y s.toNNReal))‖ ≤
        M.Cop * ∫ s in (0:ℝ)..r, ‖y₂ s.toNNReal - y s.toNNReal‖ := by
      refine (intervalIntegral.norm_integral_le_integral_norm hr).trans ?_
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hr (i1.sub i2).norm
        (((cy₂.sub cy).norm.intervalIntegrable 0 r).const_mul _) (fun s _ => hgl _ _)
    have hσp : ‖δ • mat σ (p r.toNNReal)‖ ≤ |δ| * (‖mat σ‖ * S) := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (((mat σ).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hpS _) (norm_nonneg _))) (abs_nonneg _)
    have hu' : ‖δ • u‖ = |δ| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ ‖δ • u‖ + ‖δ • mat σ (p r.toNNReal)‖ +
          ‖∫ s in (0:ℝ)..r, (M.g (y₂ s.toNNReal) - M.g (y s.toNNReal))‖ :=
          (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
      _ ≤ _ := by rw [hu']; nlinarith
  have hg := IM4.gronwall_int (u := fun r => ‖y₂ r.toNNReal - y r.toNNReal‖)
    (α := fun _ => |δ| * (‖u‖ + ‖mat σ‖ * S)) hL (cy₂.sub cy).norm
    (fun _ _ _ _ _ => le_rfl) hineq t t.2
  simpa only [Real.toNNReal_coe] using hg

/-- Small sublevel sets of a continuous function with a null zero set. -/
lemma small_level (f : ℝ → ℝ) (hf : Continuous f) (t : ℝ)
    (h0 : volume {s | s ∈ Ioc 0 t ∧ f s = 0} = 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, η ≤ η₀ →
      (volume {s | s ∈ Ioc 0 t ∧ |f s| ≤ η}).toReal ≤ ε := by
  set A : ℕ → Set ℝ := fun n => {s | s ∈ Ioc 0 t ∧ |f s| ≤ 1 / ((n : ℝ) + 1)} with hA
  have hAm : ∀ n, MeasurableSet (A n) := fun n =>
    measurableSet_Ioc.inter (measurableSet_le (continuous_abs.comp hf).measurable measurable_const)
  have hanti : Antitone A := by
    intro m n hmn s hs
    refine ⟨hs.1, hs.2.trans ?_⟩
    gcongr
  have hinter : (⋂ n, A n) = {s | s ∈ Ioc 0 t ∧ f s = 0} := by
    ext s
    simp only [hA, mem_iInter, mem_setOf_eq]
    constructor
    · intro h
      refine ⟨(h 0).1, ?_⟩
      by_contra hne
      have hpos : 0 < |f s| := abs_pos.2 hne
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      exact absurd (h n).2 (not_le.2 hn)
    · rintro ⟨h1, h2⟩ n
      refine ⟨h1, ?_⟩
      rw [h2, abs_zero]; positivity
  have hfin : volume (A 0) ≠ ∞ := by
    refine ne_top_of_le_ne_top (measure_Ioc_lt_top (a := (0:ℝ)) (b := t)).ne
      (measure_mono fun s hs => hs.1)
  have ht := tendsto_measure_iInter_atTop (μ := volume) (fun n => (hAm n).nullMeasurableSet)
    hanti ⟨0, hfin⟩
  rw [hinter, h0] at ht
  obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 (ENNReal.ofReal ε) (by simpa using hε)).exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, fun η hη => ?_⟩
  have hsub : {s | s ∈ Ioc 0 t ∧ |f s| ≤ η} ⊆ A n := fun s hs => ⟨hs.1, hs.2.trans hη⟩
  have := (measure_mono hsub).trans hn.le
  exact (ENNReal.toReal_le_of_le_ofReal hε.le this)


lemma indicator_integral (f : ℝ → ℝ) (hf : Continuous f) (t η c : ℝ) (ht : 0 ≤ t) :
    ∫ s in (0:ℝ)..t, ({s | |f s| ≤ η}.indicator (fun _ => c)) s =
      (volume {s | s ∈ Ioc 0 t ∧ |f s| ≤ η}).toReal * c := by
  have hm : MeasurableSet {s | |f s| ≤ η} :=
    measurableSet_le (continuous_abs.comp hf).measurable measurable_const
  rw [intervalIntegral.integral_of_le ht, integral_indicator hm, setIntegral_const,
    Measure.real, Measure.restrict_apply hm, smul_eq_mul]
  congr 3
  ext s; simp only [mem_inter_iff, mem_setOf_eq]; tauto

/-- Differentiability of the solution map at a path spending zero time on `{e′x = 0}`. -/
theorem phi_deriv (M : Model d) (x u : E d) (w p : Path d) (hw : Continuous w)
    (hp : Continuous p) (S : ℝ) (hpS : ∀ s, ‖p s‖ ≤ S) (t : ℝ≥0)
    (hnull : volume {s : ℝ | s ∈ Ioc 0 (t:ℝ) ∧ eDot (Phi M.g M.σ s.toNNReal (x, w)) = 0} = 0)
    (ξ : ℝ≥0 → E d) (hξc : Continuous ξ)
    (hξe : ∀ t : ℝ≥0, ξ t = u + (∫ s in (0:ℝ)..(t:ℝ),
      Alin M (ind (Phi M.g M.σ s.toNNReal (x, w))) (ξ s.toNNReal)) + mat M.σ (p t)) :
    Tendsto (fun δ : ℝ => δ⁻¹ • (Phi M.g M.σ t (x + δ • u, fun s => w s + δ • p s) -
      Phi M.g M.σ t (x, w))) (𝓝[≠] 0) (𝓝 (ξ t)) := by
  have hL := IM4.Cop_nonneg M
  have hgl := MK.g_lip M
  obtain ⟨y, hyc, hye, hyP⟩ := MN.Phi_spec M.g M.Cop hL hgl M.σ w hw x
  have hξe' : ∀ t : ℝ≥0, ξ t = u + (∫ s in (0:ℝ)..(t:ℝ),
      Alin M (ind (y s.toNNReal)) (ξ s.toNNReal)) + mat M.σ (p t) := by
    intro t; rw [hξe t]; simp only [hyP]
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hpS 0)
  set K₁ := (‖u‖ + ‖mat M.σ‖ * S) * Real.exp (M.Cop * t) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set c₀ := Real.exp (M.Cop * t) * ‖mat M.Q‖ * K₁ with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  set f : ℝ → ℝ := fun s => eDot (y s.toNNReal) with hf
  have hfc : Continuous f := eDot_cont.comp (hyc.comp continuous_real_toNNReal)
  have hnull' : volume {s | s ∈ Ioc 0 (t:ℝ) ∧ f s = 0} = 0 := by
    rw [← hnull]; congr 1; ext s; simp only [mem_setOf_eq, hf, hyP]
  -- the main estimate
  have key : ∀ δ : ℝ, δ ≠ 0 → ‖δ⁻¹ • (Phi M.g M.σ t (x + δ • u, fun s => w s + δ • p s) -
      Phi M.g M.σ t (x, w)) - ξ t‖ ≤
        c₀ * (volume {s | s ∈ Ioc 0 (t:ℝ) ∧ |f s| ≤ d * |δ| * K₁}).toReal := by
    intro δ hδ
    have hwp : Continuous (fun s => w s + δ • p s) := hw.add (hp.const_smul δ)
    obtain ⟨y₂, hy₂c, hy₂e, hy₂P⟩ := MN.Phi_spec M.g M.Cop hL hgl M.σ _ hwp (x + δ • u)
    rw [hy₂P, hyP]
    have hde := deriv_est M M.σ x u w p δ y y₂ ξ hyc hye hy₂c hy₂e hξc hξe' t
    have hlip := fun s => lip_dep M M.σ x u w p δ y y₂ hyc hye hy₂c hy₂e S hpS s
    set η := d * |δ| * K₁ with hη
    have hbound : ∀ s ∈ Icc (0:ℝ) t, ‖M.g (y₂ s.toNNReal) - M.g (y s.toNNReal) -
        Alin M (ind (y s.toNNReal)) (y₂ s.toNNReal - y s.toNNReal)‖ ≤
        ({s | |f s| ≤ η}.indicator (fun _ => ‖mat M.Q‖ * (|δ| * K₁))) s := by
      intro s hs
      have hΔ : ‖y₂ s.toNNReal - y s.toNNReal‖ ≤ |δ| * K₁ := by
        refine (hlip s.toNNReal).trans ?_
        rw [hK₁, ← mul_assoc]
        gcongr
        exact Real.toNNReal_le_iff_le_coe.2 hs.2
      have hr := g_rem M (y s.toNNReal) (y₂ s.toNNReal)
      have hQ : ‖mat M.Q (y₂ s.toNNReal - y s.toNNReal)‖ ≤ ‖mat M.Q‖ * (|δ| * K₁) :=
        ((mat M.Q).le_opNorm _).trans (mul_le_mul_of_nonneg_left hΔ (norm_nonneg _))
      have he : |eDot (y₂ s.toNNReal - y s.toNNReal)| ≤ η := by
        refine (eDot_le _).trans ?_
        rw [hη, mul_assoc]
        exact mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
      by_cases hc : |f s| ≤ η
      · rw [indicator_of_mem (show s ∈ {s | |f s| ≤ η} from hc)]
        refine hr.trans ?_
        split_ifs
        · rw [mul_one]; exact hQ
        · rw [mul_zero]; positivity
      · rw [indicator_of_notMem (show s ∉ {s | |f s| ≤ η} from hc)]
        have hnot : ¬ |eDot (y s.toNNReal)| ≤ |eDot (y₂ s.toNNReal - y s.toNNReal)| := by
          intro h; exact hc (h.trans he)
        refine hr.trans ?_
        rw [if_neg hnot, mul_zero]
    have hi1 : IntervalIntegrable (fun s : ℝ => ‖M.g (y₂ s.toNNReal) - M.g (y s.toNNReal) -
        Alin M (ind (y s.toNNReal)) (y₂ s.toNNReal - y s.toNNReal)‖) volume 0 t := by
      have cy : Continuous (fun s : ℝ => y s.toNNReal) := hyc.comp continuous_real_toNNReal
      have cy₂ : Continuous (fun s : ℝ => y₂ s.toNNReal) := hy₂c.comp continuous_real_toNNReal
      refine (((g_cont M).comp cy₂).sub ((g_cont M).comp cy)).intervalIntegrable 0 t |>.sub ?_
        |>.norm
      exact ii_Alin M (fun s => ind (y s.toNNReal)) (ind_meas.comp cy.measurable)
        (fun s => ind_mem _) _ 0 t (cy₂.sub cy).continuousOn
    have hm : MeasurableSet {s | |f s| ≤ η} :=
      measurableSet_le (continuous_abs.comp hfc).measurable measurable_const
    have hi2 : IntervalIntegrable ({s | |f s| ≤ η}.indicator (fun _ => ‖mat M.Q‖ * (|δ| * K₁)))
        volume 0 t := by
      refine IntervalIntegrable.mono_fun' (g := fun _ => ‖mat M.Q‖ * (|δ| * K₁))
        intervalIntegrable_const
        ((measurable_const.indicator hm).aestronglyMeasurable) (Eventually.of_forall fun s => ?_)
      dsimp only
      by_cases hs : s ∈ {s | |f s| ≤ η}
      · rw [indicator_of_mem hs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      · rw [indicator_of_notMem hs, norm_zero]; positivity
    have hint := (intervalIntegral.integral_mono_on t.2 hi1 hi2 hbound).trans_eq
      (indicator_integral f hfc t η (‖mat M.Q‖ * (|δ| * K₁)) t.2)
    have e1 : δ⁻¹ • (y₂ t - y t) - ξ t = δ⁻¹ • (y₂ t - y t - δ • ξ t) := by
      rw [smul_sub (δ⁻¹) (y₂ t - y t) (δ • ξ t), smul_smul, inv_mul_cancel₀ hδ, one_smul]
    rw [e1, norm_smul, norm_inv, Real.norm_eq_abs]
    have hd0 : 0 < |δ| := abs_pos.2 hδ
    calc |δ|⁻¹ * ‖y₂ t - y t - δ • ξ t‖
        ≤ |δ|⁻¹ * ((volume {s | s ∈ Ioc 0 (t:ℝ) ∧ |f s| ≤ η}).toReal *
            (‖mat M.Q‖ * (|δ| * K₁)) * Real.exp (M.Cop * t)) := by
          gcongr
          exact hde.trans (mul_le_mul_of_nonneg_right hint (Real.exp_pos _).le)
      _ = c₀ * (volume {s | s ∈ Ioc 0 (t:ℝ) ∧ |f s| ≤ η}).toReal := by
          rw [hc₀]; field_simp
  -- conclude
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨η₀, hη₀, hlev⟩ := small_level f hfc t hnull' (ε / (2 * (c₀ + 1))) (by positivity)
  refine ⟨η₀ / (d * K₁ + 1), by positivity, fun δ hδ hδd => ?_⟩
  have hδ0 : δ ≠ 0 := hδ
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (key δ hδ0) ?_
  have hη : d * |δ| * K₁ ≤ η₀ := by
    rw [Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at hδd
    have : d * |δ| * K₁ ≤ |δ| * (d * K₁ + 1) := by nlinarith [abs_nonneg δ]
    linarith
  have h1 := hlev _ hη
  calc c₀ * (volume {s | s ∈ Ioc 0 (t:ℝ) ∧ |f s| ≤ d * |δ| * K₁}).toReal
      ≤ c₀ * (ε / (2 * (c₀ + 1))) := mul_le_mul_of_nonneg_left h1 hc₀0
    _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

end GPhNGIDiffusion.OccupationCLT.BS


open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal

namespace GPhNGIDiffusion.OccupationCLT.BS

open GPhNGIDiffusion.OccupationCLT GPhNGIDiffusion.OccupationCLT.MK

variable {d : ℕ}

lemma Alin_gradTilde (M : Model d) (z v : E d) : Alin M (ind z) v = M.gradTilde z v := by
  unfold Alin ind Model.gradTilde
  split_ifs <;> simp

theorem flow_derivative_proof (M : Model d) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℝ≥0 → Ω → E d) (X : E d → ℝ≥0 → Ω → E d)
    (hX : IsDiffusion M P B X) (x u : E d) :
    ∀ᵐ ω ∂P, ∃ ξ : ℝ≥0 → E d, Continuous ξ ∧
      (∀ t : ℝ≥0, ξ t = u + ∫ s in (0 : ℝ)..(t : ℝ), M.gradTilde (X x s.toNNReal ω) (ξ s.toNNReal)) ∧
      ∀ t : ℝ≥0, HasDerivAt (fun δ : ℝ => X (x + δ • u) t ω) (ξ t) 0 ∧
        ‖ξ t‖ ≤ ‖u‖ * Real.exp (M.Cop * t) := by
  filter_upwards [hyperplane_time_null M P B X hX x] with ω hω
  have hsol := hX.2.2
  have hw : Continuous (pathOf B ω) := hX.2.1.2.1 ω
  have hyc : Continuous fun s : ℝ => X x s.toNNReal ω := (hsol x ω).1.comp continuous_real_toNNReal
  set θ : ℝ → ℝ := fun s => ind (X x s.toNNReal ω) with hθ
  have hθm : Measurable θ := ind_meas.comp hyc.measurable
  obtain ⟨ξ, hξc, hξe⟩ := lin_exists M M.σ θ hθm (fun s => ind_mem _) u 0 continuous_const
  have hξe0 : ∀ t : ℝ≥0, ξ t = u + ∫ s in (0:ℝ)..(t:ℝ), Alin M (θ s) (ξ s.toNNReal) := by
    intro t; rw [hξe t]; simp
  refine ⟨ξ, hξc, fun t => ?_, fun t => ?_⟩
  · rw [hξe0 t]; simp only [hθ, Alin_gradTilde]
  have hξe' : ∀ t : ℝ≥0, ξ t = u + (∫ s in (0:ℝ)..(t:ℝ),
      Alin M (ind (Phi M.g M.σ s.toNNReal (x, pathOf B ω))) (ξ s.toNNReal)) + mat M.σ ((0 : Path d) t) := by
    intro t; rw [hξe0 t]; simp [Phi_flow M B X hsol, hθ]
  have hnull : volume {s : ℝ | s ∈ Ioc 0 (t:ℝ) ∧
      eDot (Phi M.g M.σ s.toNNReal (x, pathOf B ω)) = 0} = 0 := by
    refine measure_mono_null (fun s hs => ?_) hω
    simp only [mem_setOf_eq, Phi_flow M B X hsol] at hs ⊢
    exact ⟨hs.1.1.le, hs.2⟩
  have hd := phi_deriv M x u (pathOf B ω) 0 hw continuous_const 0 (fun s => by simp) t hnull
    ξ hξc hξe'
  have e1 : ∀ δ : ℝ, Phi M.g M.σ t (x + δ • u, fun s => pathOf B ω s + δ • (0 : Path d) s) =
      X (x + δ • u) t ω := by
    intro δ
    have : (fun s => pathOf B ω s + δ • (0 : Path d) s) = pathOf B ω := by
      funext s; simp
    rw [this, Phi_flow M B X hsol]
  simp only [e1, Phi_flow M B X hsol] at hd
  have hder : HasDerivAt (fun δ : ℝ => X (x + δ • u) t ω) (ξ t) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simpa [zero_add, zero_smul, add_zero] using hd
  refine ⟨hder, ?_⟩
  have hb : ∀ δ : ℝ, ‖δ⁻¹ • (X (x + δ • u) t ω - X x t ω)‖ ≤ ‖u‖ * Real.exp (M.Cop * t) := by
    intro δ
    rcases eq_or_ne δ 0 with h0 | h0
    · simp [h0]; positivity
    have hl := IM4.flow_lip M B X hsol (x + δ • u) x ω t t.2
    simp only [Real.toNNReal_coe, add_sub_cancel_left, norm_smul] at hl
    rw [norm_smul, norm_inv, Real.norm_eq_abs] at *
    have hd0 : 0 < |δ| := abs_pos.2 h0
    calc |δ|⁻¹ * ‖X (x + δ • u) t ω - X x t ω‖
        ≤ |δ|⁻¹ * (|δ| * ‖u‖ * Real.exp (M.Cop * t)) := by gcongr
      _ = ‖u‖ * Real.exp (M.Cop * t) := by field_simp
  exact le_of_tendsto hd.norm (Eventually.of_forall hb)

end GPhNGIDiffusion.OccupationCLT.BS

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem solution {d : ℕ} (M : GPhNGIDiffusion.OccupationCLT.Model d) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (X : GPhNGIDiffusion.OccupationCLT.E d → ℝ≥0 → Ω → GPhNGIDiffusion.OccupationCLT.E d)
    (hX : GPhNGIDiffusion.OccupationCLT.IsDiffusion M P B X) (x u : GPhNGIDiffusion.OccupationCLT.E d) :
    ∀ᵐ ω ∂P, ∃ ξ : ℝ≥0 → GPhNGIDiffusion.OccupationCLT.E d, Continuous ξ ∧
      (∀ t : ℝ≥0, ξ t = u + ∫ s in (0 : ℝ)..(t : ℝ), M.gradTilde (X x s.toNNReal ω) (ξ s.toNNReal)) ∧
      ∀ t : ℝ≥0, HasDerivAt (fun δ : ℝ => X (x + δ • u) t ω) (ξ t) 0 ∧
        ‖ξ t‖ ≤ ‖u‖ * Real.exp (M.Cop * t) :=
  GPhNGIDiffusion.OccupationCLT.BS.flow_derivative_proof M P B X hX x u
