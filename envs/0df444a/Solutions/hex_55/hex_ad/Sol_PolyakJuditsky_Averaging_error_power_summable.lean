-- Prove2me | solution 1 for PolyakJuditsky.Averaging.error_power_summable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:24:38.027087+00:00
-- url     : https://prove2.me/submissions/183b2bf9-4e12-481a-ba46-ee6b41862d38

import Mathlib
import Definitions.hex_33.hex_28.Def_PolyakJuditsky_Averaging_Model
import Definitions.hex_c5.hex_70.Def_PolyakJuditsky_Averaging_Assumptions
import Theorems.hex_6b.hex_3d.Thm_PolyakJuditsky_Averaging_iterate_tendsto_ae
open MeasureTheory ProbabilityTheory Filter Topology
namespace PJ_F2
open PolyakJuditsky.Averaging
theorem chung (γ u : ℕ → ℝ) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (T : ℕ)
    (hpos : ∀ t, 1 ≤ t → 0 < γ t) (hγ0 : Tendsto γ atTop (𝓝 0))
    (ho : (fun t => (γ t - γ (t + 1)) / γ t) =o[atTop] γ)
    (hu0 : ∀ t, 0 ≤ u t)
    (hu : ∀ t, T ≤ t → u (t + 1) ≤ (1 - a * γ (t + 1)) * u t + b * γ (t + 1) ^ 2) :
    ∃ C : ℝ, ∀ᶠ t in atTop, u t ≤ C * γ t := by
  have h1 : ∀ᶠ t in atTop, ‖(γ t - γ (t + 1)) / γ t‖ ≤ (a / 4) * ‖γ t‖ :=
    ho.bound (by positivity)
  have h2 : ∀ᶠ t in atTop, γ t < 1 / a := hγ0.eventually (gt_mem_nhds (by positivity))
  obtain ⟨t1, ht1⟩ := (h1.and h2).exists_forall_of_atTop
  set s := max t1 (max T 1) with hsdef
  have key : ∀ t, s ≤ t → u (t + 1) / γ (t + 1) ≤
      (1 - a / 2 * γ (t + 1)) * (u t / γ t) + b * γ (t + 1) := by
    intro t ht
    have hts : t1 ≤ t ∧ T ≤ t ∧ 1 ≤ t := ⟨le_trans (le_max_left _ _) ht,
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht,
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht⟩
    have hg := hpos t hts.2.2
    have hg' := hpos (t + 1) (by omega)
    obtain ⟨hA, hB⟩ := ht1 t hts.1
    obtain ⟨-, hB'⟩ := ht1 (t + 1) (by omega)
    set g := γ t
    set g' := γ (t + 1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hg, div_le_iff₀ hg] at hA
    have hag : a * g < 1 := by rw [lt_div_iff₀ ha] at hB; linarith
    have hag' : a * g' < 1 := by rw [lt_div_iff₀ ha] at hB'; linarith
    have hd : |g - g'| ≤ a / 4 * g * g := by linarith
    have hd1 := abs_le.1 hd
    have hlow : 3 / 4 * g ≤ g' := by nlinarith
    have hup : g' ≤ 5 / 4 * g := by nlinarith
    have hx : 3 / 8 * g ≤ g - g' / 2 := by linarith
    have h5 : (3 / 4 * g) * (3 / 8 * g) ≤ g' * (g - g' / 2) :=
      mul_le_mul hlow hx (by positivity) hg'.le
    have h6 := mul_le_mul_of_nonneg_left h5 ha.le
    have hcoef : (1 - a * g') * g ≤ (1 - a / 2 * g') * g' := by nlinarith
    have hu1 := hu t hts.2.1
    rw [div_le_iff₀ hg']
    have e1 : ((1 - a / 2 * g') * (u t / g) + b * g') * g' =
        (1 - a / 2 * g') * g' * u t / g + b * g' ^ 2 := by field_simp
    rw [e1]
    have hut := hu0 t
    have e2 : (1 - a * g') * u t ≤ (1 - a / 2 * g') * g' * u t / g := by
      rw [le_div_iff₀ hg]
      have := mul_le_mul_of_nonneg_right hcoef hut
      linarith
    linarith
  set M := max (u s / γ s) (2 * b / a) with hM
  have hbnd : ∀ t, s ≤ t → u t / γ t ≤ M := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact le_max_left _ _
    | succ t ht ih =>
      have hk := key t ht
      have hts1 : t1 ≤ t + 1 := le_trans (le_trans (le_max_left t1 (max T 1)) ht) (by omega)
      obtain ⟨-, hB'⟩ := ht1 (t + 1) hts1
      have h1t : 1 ≤ t := le_trans (le_trans (le_max_right T 1) (le_max_right t1 (max T 1))) ht
      have hg' := hpos (t + 1) (by omega)
      have hag' : a * γ (t + 1) < 1 := by rw [lt_div_iff₀ ha] at hB'; linarith
      have hc0 : 0 ≤ 1 - a / 2 * γ (t + 1) := by nlinarith
      have hM2 : 2 * b / a ≤ M := le_max_right _ _
      have hM3 : b ≤ a / 2 * M := by
        rw [div_le_iff₀ ha] at hM2; linarith
      have := mul_le_mul_of_nonneg_left ih hc0
      nlinarith
  refine ⟨M, eventually_atTop.2 ⟨s, fun t ht => ?_⟩⟩
  have hg := hpos t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
  have := hbnd t ht
  rwa [div_le_iff₀ hg] at this
theorem rpow_le_tangent (y s p : ℝ) (hy : 0 ≤ y) (hs : 0 < s) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    y ^ p ≤ s ^ (p - 1) * (p * y + (1 - p) * s) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hp0.le (by linarith : 0 ≤ 1 - p) hy hs.le
    (by ring)
  have h2 : s ^ (p - 1) * s ^ (1 - p) = 1 := by
    rw [← Real.rpow_add hs]; simp
  have h3 : 0 < s ^ (p - 1) := Real.rpow_pos_of_pos hs _
  calc y ^ p = s ^ (p - 1) * (y ^ p * s ^ (1 - p)) := by
        rw [mul_comm (y ^ p), ← mul_assoc, h2, one_mul]
    _ ≤ s ^ (p - 1) * (p * y + (1 - p) * s) := mul_le_mul_of_nonneg_left h h3.le
theorem ae_summable_of_summable_integral {Ω : Type*} {m0 : MeasurableSpace Ω} (P : Measure Ω)
    (Z : ℕ → Ω → ℝ) (hnn : ∀ t ω, 0 ≤ Z t ω) (hint : ∀ t, Integrable (Z t) P)
    (hs : Summable fun t => ∫ ω, Z t ω ∂P) : ∀ᵐ ω ∂P, Summable fun t => Z t ω := by
  have h1 : ∫⁻ ω, ∑' t, ENNReal.ofReal (Z t ω) ∂P = ∑' t, ENNReal.ofReal (∫ ω, Z t ω ∂P) := by
    rw [lintegral_tsum (fun t => (hint t).aemeasurable.ennreal_ofReal)]
    congr 1; funext t
    rw [ofReal_integral_eq_lintegral_ofReal (hint t) (ae_of_all _ (hnn t))]
  have h2 : ∑' t, ENNReal.ofReal (∫ ω, Z t ω ∂P) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun t => integral_nonneg (hnn t)) hs]
    exact ENNReal.ofReal_ne_top
  have h3 := ae_lt_top' (AEMeasurable.ennreal_tsum (fun t => (hint t).aemeasurable.ennreal_ofReal))
    (h1 ▸ h2)
  filter_upwards [h3] with ω hω
  have := ENNReal.summable_toReal hω.ne
  refine this.congr (fun t => ?_)
  exact ENNReal.toReal_ofReal (hnn t ω)
theorem aux_lvc_inner_grad {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (y v : EuclideanSpace ℝ (Fin N)) :
    inner ℝ (gradient V y) v = fderiv ℝ V y v := by
  simp [gradient, InnerProductSpace.toDual_symm_apply]
theorem aux_lvc_descent {N : ℕ} (V : EuclideanSpace ℝ (Fin N) → ℝ) (hV : Differentiable ℝ V)
    (L : ℝ) (hL0 : 0 ≤ L) (hL : ∀ x y, ‖gradient V x - gradient V y‖ ≤ L * ‖x - y‖)
    (a h : EuclideanSpace ℝ (Fin N)) :
    V (a + h) ≤ V a + inner ℝ (gradient V a) h + L * ‖h‖ ^ 2 := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => V (a + s • h))
      (inner ℝ (gradient V (a + s • h)) h) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => a + s • h) h s := by
      simpa using ((hasDerivAt_id s).smul_const h).const_add a
    have h2 := (hV (a + s • h)).hasFDerivAt.comp_hasDerivAt s h1
    rw [aux_lvc_inner_grad]
    exact h2
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun s : ℝ => V (a + s • h))
    (fun s => inner ℝ (gradient V (a + s • h)) h) zero_lt_one
    (fun s _ => (hderiv s).continuousAt.continuousWithinAt) (fun s _ => hderiv s)
  simp only [one_smul, zero_smul, add_zero, sub_zero, div_one] at hc'
  have key : inner ℝ (gradient V (a + c • h)) h - inner ℝ (gradient V a) h ≤ L * ‖h‖ ^ 2 := by
    rw [← inner_sub_left]
    calc inner ℝ (gradient V (a + c • h) - gradient V a) h
        ≤ ‖gradient V (a + c • h) - gradient V a‖ * ‖h‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖(a + c • h) - a‖) * ‖h‖ := by gcongr; exact hL _ _
      _ = L * c * ‖h‖ ^ 2 := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc.1.le]; ring
      _ ≤ L * ‖h‖ ^ 2 := by
        have h1 := hc.2.le
        have h2 : 0 ≤ L * ‖h‖ ^ 2 := by positivity
        nlinarith
  linarith
set_option maxHeartbeats 4000000 in
theorem main {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ ξ0 : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (G S : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (hR : Continuous R) (h31 : LyapunovAssumption R xstar V)
    (h32 : LinearizationAssumption R xstar G lam)
    (h33 : NoiseAssumption P ℱ x₀ γ R ξ ξ0 xstar S) (h34 : StepAssumption γ lam) :
    ∀ᵐ ω ∂P, Summable (fun t : ℕ => ‖saIterate x₀ γ R ξ t ω - xstar‖ ^ (1 + lam) *
      ((t + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  classical
  have hconv := iterate_tendsto_ae P ℱ x₀ xstar γ R ξ ξ0 V G S lam hR h31 h32 h33 h34
  obtain ⟨hVd, lam₁, α, ε, L, hlam₁, hα, hε, hL, hVlow, hLip, hV0, hpos, hloc⟩ := h31
  obtain ⟨hlam0, hlam1, -, -⟩ := h32
  obtain ⟨K₂, hK₂⟩ := h33.growth
  set K : ℝ := max K₂ 0 with hKdef
  have hK0 : 0 ≤ K := le_max_right _ _
  obtain ⟨x, hx⟩ : ∃ x : ℕ → Ω → EuclideanSpace ℝ (Fin N), x = saIterate x₀ γ R ξ := ⟨_, rfl⟩
  have hxsucc : ∀ t, x (t + 1) = fun ω => x t ω - γ (t + 1) • (R (x t ω) + ξ (t + 1) ω) := by
    intro t; subst hx; rfl
  have hx0 : x 0 = fun _ => x₀ := by subst hx; rfl
  have hK₂' : ∀ t, ∀ᵐ ω ∂P, P[fun ω' => ‖ξ (t + 1) ω'‖ ^ 2 | ℱ t] ω + ‖R (x t ω)‖ ^ 2
      ≤ K₂ * (1 + ‖x t ω‖ ^ 2) := by subst hx; exact hK₂
  have hconv' : ∀ᵐ ω ∂P, Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by subst hx; exact hconv
  suffices hmain : ∀ᵐ ω ∂P, Summable (fun t : ℕ => ‖x t ω - xstar‖ ^ (1 + lam) *
      ((t + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) by
    subst hx; exact hmain
  clear hK₂ hconv
  have hξm : ∀ t, Measurable[ℱ t] (ξ t) := h33.adapted
  have hxm : ∀ t, Measurable[ℱ t] (x t) := by
    intro t
    induction t with
    | zero => rw [hx0]; exact measurable_const
    | succ t ih =>
      have ih' : Measurable[ℱ (t + 1)] (x t) := ih.mono (ℱ.mono (Nat.le_succ t)) le_rfl
      rw [hxsucc]
      have h1 : Measurable[ℱ (t + 1)] (fun ω => R (x t ω) + ξ (t + 1) ω) :=
        (hR.measurable.comp ih').add (hξm (t + 1))
      have h2 : Measurable[ℱ (t + 1)] (fun ω => γ (t + 1) • (R (x t ω) + ξ (t + 1) ω)) :=
        h1.const_smul (γ (t + 1))
      exact ih'.sub h2
  have hcnn : ∀ t, ∀ᵐ ω ∂P, 0 ≤ P[fun ω' => ‖ξ (t + 1) ω'‖ ^ 2 | ℱ t] ω := fun t =>
    condExp_nonneg (ae_of_all _ fun ω => by positivity)
  have hgrow : ∀ t, ∀ᵐ ω ∂P, P[fun ω' => ‖ξ (t + 1) ω'‖ ^ 2 | ℱ t] ω + ‖R (x t ω)‖ ^ 2
      ≤ K * (1 + ‖x t ω‖ ^ 2) := by
    intro t
    filter_upwards [hK₂' t] with ω hω
    have : K₂ * (1 + ‖x t ω‖ ^ 2) ≤ K * (1 + ‖x t ω‖ ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  have hRb : ∀ t, ∀ᵐ ω ∂P, ‖R (x t ω)‖ ^ 2 ≤ K * (1 + ‖x t ω‖ ^ 2) := by
    intro t; filter_upwards [hgrow t, hcnn t] with ω h1 h2; linarith
  have hξL2 : ∀ t, MemLp (ξ t) 2 P := h33.memLp
  have hRL2 : ∀ t, MemLp (x t) 2 P → MemLp (fun ω => R (x t ω)) 2 P := by
    intro t ih
    refine MemLp.of_le (g := fun ω => (K + 1) * (1 + ‖x t ω‖)) ?_ ?_ ?_
    · have h1 : MemLp (fun _ : Ω => (1 : ℝ)) 2 P := memLp_const 1
      have h2 : MemLp (fun ω => ‖x t ω‖) 2 P := ih.norm
      have h3 : MemLp (fun ω => (1 : ℝ) + ‖x t ω‖) 2 P := h1.add h2
      exact h3.const_mul (K + 1)
    · exact hR.comp_aestronglyMeasurable ih.1
    · filter_upwards [hRb t] with ω hω
      have hn := norm_nonneg (x t ω)
      have hr := norm_nonneg (R (x t ω))
      rw [Real.norm_of_nonneg (by positivity)]
      have h2 : ‖R (x t ω)‖ ^ 2 ≤ ((K + 1) * (1 + ‖x t ω‖)) ^ 2 := by
        calc ‖R (x t ω)‖ ^ 2 ≤ K * (1 + ‖x t ω‖ ^ 2) := hω
          _ ≤ (K + 1) ^ 2 * (1 + ‖x t ω‖) ^ 2 := by
            apply mul_le_mul <;> nlinarith
          _ = ((K + 1) * (1 + ‖x t ω‖)) ^ 2 := by ring
      exact (pow_le_pow_iff_left₀ hr (by positivity) two_ne_zero).1 h2
  have hxL2 : ∀ t, MemLp (x t) 2 P := by
    intro t
    induction t with
    | zero => rw [hx0]; exact memLp_const x₀
    | succ t ih =>
      rw [hxsucc]
      have h1 : MemLp (fun ω => R (x t ω) + ξ (t + 1) ω) 2 P := (hRL2 t ih).add (hξL2 (t + 1))
      have h2 : MemLp (fun ω => γ (t + 1) • (R (x t ω) + ξ (t + 1) ω)) 2 P :=
        h1.const_smul (γ (t + 1))
      exact ih.sub h2
  have hxsq : ∀ t, Integrable (fun ω => ‖x t ω‖ ^ 2) P := fun t =>
    (memLp_two_iff_integrable_sq_norm (hxL2 t).1).1 (hxL2 t)
  have hξsq : ∀ t, Integrable (fun ω => ‖ξ t ω‖ ^ 2) P := fun t =>
    (memLp_two_iff_integrable_sq_norm (hξL2 t).1).1 (hξL2 t)
  have hRsq : ∀ t, Integrable (fun ω => ‖R (x t ω)‖ ^ 2) P := fun t =>
    (memLp_two_iff_integrable_sq_norm (hRL2 t (hxL2 t)).1).1 (hRL2 t (hxL2 t))
  have hpoly : ∀ t (A B : ℝ), Integrable (fun ω => A + B * ‖x t ω‖ ^ 2) P := fun t A B =>
    (integrable_const A).add ((hxsq t).const_mul B)
  set c₁ : ℝ := ‖gradient V 0‖ with hc₁
  have hc₁0 : 0 ≤ c₁ := norm_nonneg _
  have hVnn : ∀ y, 0 ≤ V y := fun y => le_trans (by positivity) (hVlow y)
  have hVup : ∀ y, V y ≤ (c₁ + L) * (1 + ‖y‖ ^ 2) := by
    intro y
    have h := aux_lvc_descent V hVd L hL.le hLip 0 y
    rw [zero_add, hV0] at h
    have h2 : inner ℝ (gradient V 0) y ≤ c₁ * ‖y‖ := real_inner_le_norm _ _
    have hy := norm_nonneg y
    have h3 : ‖y‖ ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg (‖y‖ - 1)]
    nlinarith
  have hgb : ∀ y, ‖gradient V y‖ ≤ c₁ + L * ‖y‖ := by
    intro y
    have h1 := hLip y 0
    have h2 := norm_sub_norm_le (gradient V y) (gradient V 0)
    rw [sub_zero] at h1
    linarith
  set Vt : ℕ → Ω → ℝ := fun t ω => V (x t ω - xstar) with hVtdef
  have hVtmeas : ∀ t, Measurable[ℱ t] (Vt t) := fun t =>
    hVd.continuous.measurable.comp ((hxm t).sub measurable_const)
  have hVti : ∀ t, Integrable (Vt t) P := by
    intro t
    refine (hpoly t ((c₁ + L) * (1 + 2 * ‖xstar‖ ^ 2)) (2 * (c₁ + L))).mono'
      ((hVtmeas t).mono (ℱ.le t) le_rfl).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hVnn _)]
    have h1 := hVup (x t ω - xstar)
    have h2 : ‖x t ω - xstar‖ ≤ ‖x t ω‖ + ‖xstar‖ := norm_sub_le _ _
    have h3 := norm_nonneg (x t ω - xstar)
    have h4 : ‖x t ω - xstar‖ ^ 2 ≤ 2 * ‖x t ω‖ ^ 2 + 2 * ‖xstar‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x t ω‖ - ‖xstar‖)]
    have h5 : 0 ≤ c₁ + L := by linarith
    calc Vt t ω ≤ (c₁ + L) * (1 + ‖x t ω - xstar‖ ^ 2) := h1
      _ ≤ (c₁ + L) * (1 + (2 * ‖x t ω‖ ^ 2 + 2 * ‖xstar‖ ^ 2)) := by gcongr
      _ = _ := by ring
  have hgcont : Continuous (gradient V) := by
    have : LipschitzWith ⟨L, hL.le⟩ (gradient V) :=
      LipschitzWith.of_dist_le_mul fun y z => by rw [dist_eq_norm, dist_eq_norm]; exact hLip y z
    exact this.continuous
  have hgm : ∀ t, Measurable[ℱ t] (fun ω => gradient V (x t ω - xstar)) := fun t =>
    hgcont.measurable.comp ((hxm t).sub measurable_const)
  have hDi : ∀ t, Integrable (fun ω => inner ℝ (gradient V (x t ω - xstar)) (R (x t ω))) P := by
    intro t
    set D : ℝ := c₁ + L * ‖xstar‖ with hDdef
    refine ((hpoly t (2 * D ^ 2) (2 * L ^ 2)).add (hRsq t)).mono' ?_ (ae_of_all _ fun ω => ?_)
    · exact (((hgm t).mono (ℱ.le t) le_rfl).inner
        (hR.measurable.comp ((hxm t).mono (ℱ.le t) le_rfl))).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, Pi.add_apply]
      have h1 := abs_real_inner_le_norm (gradient V (x t ω - xstar)) (R (x t ω))
      have h2 : ‖gradient V (x t ω - xstar)‖ ≤ D + L * ‖x t ω‖ := by
        have h3 := hgb (x t ω - xstar)
        have h4 : ‖x t ω - xstar‖ ≤ ‖x t ω‖ + ‖xstar‖ := norm_sub_le _ _
        have h5 : L * ‖x t ω - xstar‖ ≤ L * (‖x t ω‖ + ‖xstar‖) :=
          mul_le_mul_of_nonneg_left h4 hL.le
        simp only [hDdef]; linarith
      have hg0 := norm_nonneg (gradient V (x t ω - xstar))
      have hr0 := norm_nonneg (R (x t ω))
      have hx0' := norm_nonneg (x t ω)
      have hD0 : 0 ≤ D := by positivity
      have h6 : ‖gradient V (x t ω - xstar)‖ ^ 2 ≤ 2 * D ^ 2 + 2 * L ^ 2 * ‖x t ω‖ ^ 2 := by
        have h7 : ‖gradient V (x t ω - xstar)‖ ^ 2 ≤ (D + L * ‖x t ω‖) ^ 2 :=
          pow_le_pow_left₀ hg0 h2 2
        nlinarith [sq_nonneg (D - L * ‖x t ω‖)]
      nlinarith [sq_nonneg (‖gradient V (x t ω - xstar)‖ - ‖R (x t ω)‖)]
  set E : ℕ → ℕ → Set Ω := fun T t => {ω | ∀ s ∈ Finset.Icc T t, ‖x s ω - xstar‖ ≤ ε} with hEdef
  have hEm : ∀ T t, MeasurableSet[ℱ t] (E T t) := by
    intro T t
    have hE : E T t = ⋂ s ∈ Finset.Icc T t, {ω | ‖x s ω - xstar‖ ≤ ε} := by
      ext ω; simp [hEdef]
    rw [hE]
    refine Finset.measurableSet_biInter _ (fun s hs => ?_)
    have hst : s ≤ t := (Finset.mem_Icc.1 hs).2
    have h2 : Measurable[ℱ t] (x s) := (hxm s).mono (ℱ.mono hst) le_rfl
    have h1 : Measurable[ℱ t] (fun ω => ‖x s ω - xstar‖) :=
      continuous_norm.measurable.comp (h2.sub measurable_const)
    exact h1 measurableSet_Iic
  have hEm0 : ∀ T t, MeasurableSet (E T t) := fun T t => ℱ.le t _ (hEm T t)
  have hEsub : ∀ T t, E T (t + 1) ⊆ E T t := fun T t ω hω s hs =>
    hω s (Finset.Icc_subset_Icc le_rfl (Nat.le_succ t) hs)
  have hEin : ∀ T t, T ≤ t → ∀ ω ∈ E T t, ‖x t ω - xstar‖ ≤ ε := fun T t h ω hω =>
    hω t (Finset.mem_Icc.2 ⟨h, le_rfl⟩)
  set B : ℝ := 1 + (ε + ‖xstar‖) ^ 2 with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hstep : ∀ T t, T ≤ t → ∫ ω in E T t, Vt (t + 1) ω ∂P ≤
      (1 - lam₁ * γ (t + 1)) * ∫ ω in E T t, Vt t ω ∂P + 2 * L * K * B * γ (t + 1) ^ 2 := by
    intro T t hTt
    have hc : 0 < γ (t + 1) := h34.1 (t + 1) (by omega)
    set c := γ (t + 1) with hcdef
    set k : ℝ := 2 * L * c ^ 2 with hkdef
    have hk0 : 0 ≤ k := by positivity
    set gt : Ω → EuclideanSpace ℝ (Fin N) := fun ω => (-c) • gradient V (x t ω - xstar)
      with hgtdef
    set Fs : Ω → ℝ := fun ω => Vt t ω - c * inner ℝ (gradient V (x t ω - xstar)) (R (x t ω))
      + k * ‖R (x t ω)‖ ^ 2 with hFsdef
    set F2 : Ω → ℝ := fun ω => innerSL ℝ (gt ω) (ξ (t + 1) ω) with hF2def
    set F3 : Ω → ℝ := fun ω => k * ‖ξ (t + 1) ω‖ ^ 2 with hF3def
    have hgtmeas : Measurable[ℱ t] gt := (hgm t).const_smul (-c)
    have hgtm : StronglyMeasurable[ℱ t] gt := hgtmeas.stronglyMeasurable
    have hFsi : Integrable Fs P := ((hVti t).sub ((hDi t).const_mul c)).add ((hRsq t).const_mul k)
    have hF3i : Integrable F3 P := (hξsq (t + 1)).const_mul k
    set D : ℝ := c₁ + L * ‖xstar‖ with hDdef
    have hF2i : Integrable F2 P := by
      refine ((hpoly t (2 * c ^ 2 * D ^ 2) (2 * c ^ 2 * L ^ 2)).add (hξsq (t + 1))).mono' ?_
        (ae_of_all _ fun ω => ?_)
      · have hm1 : Measurable gt := hgtmeas.mono (ℱ.le t) le_rfl
        have hm2 : Measurable (ξ (t + 1)) := (hξm (t + 1)).mono (ℱ.le (t + 1)) le_rfl
        exact (hm1.inner hm2).aestronglyMeasurable
      · simp only [hF2def, innerSL_apply_apply, Real.norm_eq_abs, Pi.add_apply]
        have h1 := abs_real_inner_le_norm (gt ω) (ξ (t + 1) ω)
        have h2 : ‖gt ω‖ ≤ c * (D + L * ‖x t ω‖) := by
          simp only [hgtdef]
          rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc]
          apply mul_le_mul_of_nonneg_left _ hc.le
          have h3 := hgb (x t ω - xstar)
          have h4 : ‖x t ω - xstar‖ ≤ ‖x t ω‖ + ‖xstar‖ := norm_sub_le _ _
          have h5 : L * ‖x t ω - xstar‖ ≤ L * (‖x t ω‖ + ‖xstar‖) :=
            mul_le_mul_of_nonneg_left h4 hL.le
          simp only [hDdef]; linarith
        have hg0 := norm_nonneg (gt ω)
        have hz0 := norm_nonneg (ξ (t + 1) ω)
        have hx0' := norm_nonneg (x t ω)
        have hD0 : 0 ≤ D := by positivity
        have h6 : ‖gt ω‖ ^ 2 ≤ 2 * c ^ 2 * D ^ 2 + 2 * c ^ 2 * L ^ 2 * ‖x t ω‖ ^ 2 := by
          have h7 : ‖gt ω‖ ^ 2 ≤ (c * (D + L * ‖x t ω‖)) ^ 2 :=
            pow_le_pow_left₀ hg0 h2 2
          nlinarith [sq_nonneg (D - L * ‖x t ω‖)]
        nlinarith [sq_nonneg (‖gt ω‖ - ‖ξ (t + 1) ω‖)]
    have hpt : ∀ ω, Vt (t + 1) ω ≤ Fs ω + F2 ω + F3 ω := by
      intro ω
      simp only [hFsdef, hF2def, hF3def, hgtdef, hVtdef, innerSL_apply_apply]
      have hxe : x (t + 1) ω - xstar
          = (x t ω - xstar) + (-c) • (R (x t ω) + ξ (t + 1) ω) := by
        rw [hxsucc]; simp only [neg_smul]; abel
      rw [hxe]
      have hd := aux_lvc_descent V hVd L hL.le hLip (x t ω - xstar)
        ((-c) • (R (x t ω) + ξ (t + 1) ω))
      have hin : inner ℝ (gradient V (x t ω - xstar)) ((-c) • (R (x t ω) + ξ (t + 1) ω))
          = -c * inner ℝ (gradient V (x t ω - xstar)) (R (x t ω))
            + inner ℝ ((-c) • gradient V (x t ω - xstar)) (ξ (t + 1) ω) := by
        rw [inner_smul_right, inner_add_right, real_inner_smul_left]; ring
      have hnr : ‖(-c) • (R (x t ω) + ξ (t + 1) ω)‖ ^ 2
          ≤ 2 * c ^ 2 * ‖R (x t ω)‖ ^ 2 + 2 * c ^ 2 * ‖ξ (t + 1) ω‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hc, mul_pow]
        have h1 := norm_add_le (R (x t ω)) (ξ (t + 1) ω)
        have h2 := norm_nonneg (R (x t ω) + ξ (t + 1) ω)
        have h3 : ‖R (x t ω) + ξ (t + 1) ω‖ ^ 2 ≤ 2 * ‖R (x t ω)‖ ^ 2 + 2 * ‖ξ (t + 1) ω‖ ^ 2 := by
          nlinarith [sq_nonneg (‖R (x t ω)‖ - ‖ξ (t + 1) ω‖), norm_nonneg (R (x t ω)),
            norm_nonneg (ξ (t + 1) ω)]
        have h4 : 0 ≤ c ^ 2 := by positivity
        calc c ^ 2 * ‖R (x t ω) + ξ (t + 1) ω‖ ^ 2
            ≤ c ^ 2 * (2 * ‖R (x t ω)‖ ^ 2 + 2 * ‖ξ (t + 1) ω‖ ^ 2) :=
              mul_le_mul_of_nonneg_left h3 h4
          _ = _ := by ring
      have hRp : 0 ≤ inner ℝ (gradient V (x t ω - xstar)) (R (x t ω)) := by
        by_cases hxx : x t ω = xstar
        · have h1 := hloc (x t ω) (by rw [hxx, sub_self, norm_zero]; exact hε.le)
          have h2 := hVnn (x t ω - xstar)
          have h3 : 0 ≤ lam₁ * V (x t ω - xstar) := mul_nonneg hlam₁.le h2
          linarith
        · exact (hpos (x t ω) hxx).le
      have hcR : 0 ≤ c * inner ℝ (gradient V (x t ω - xstar)) (R (x t ω)) := mul_nonneg hc.le hRp
      have hLn : L * ‖(-c) • (R (x t ω) + ξ (t + 1) ω)‖ ^ 2
          ≤ L * (2 * c ^ 2 * ‖R (x t ω)‖ ^ 2 + 2 * c ^ 2 * ‖ξ (t + 1) ω‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hnr hL.le
      simp only [hkdef]
      nlinarith
    have hEt := hEm T t
    have s1 : ∫ ω in E T t, Vt (t + 1) ω ∂P ≤ ∫ ω in E T t, (Fs ω + F2 ω + F3 ω) ∂P :=
      setIntegral_mono_on (hVti (t + 1)).integrableOn ((hFsi.add hF2i).add hF3i).integrableOn
        (hEm0 T t) (fun ω _ => hpt ω)
    have s2 : ∫ ω in E T t, (Fs ω + F2 ω + F3 ω) ∂P = ∫ ω in E T t, Fs ω ∂P
        + ∫ ω in E T t, F2 ω ∂P + ∫ ω in E T t, F3 ω ∂P := by
      rw [integral_add (f := fun ω => Fs ω + F2 ω) (hFsi.add hF2i).integrableOn hF3i.integrableOn,
        integral_add hFsi.integrableOn hF2i.integrableOn]
    have s3 : ∫ ω in E T t, F2 ω ∂P = 0 := by
      rw [← setIntegral_condExp (ℱ.le t) hF2i hEt]
      have h5 : P[F2 | ℱ t] =ᵐ[P] fun ω => innerSL ℝ (gt ω) (P[ξ (t + 1) | ℱ t] ω) :=
        condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hgtm hF2i
          ((hξL2 (t + 1)).integrable one_le_two)
      have h6 := h33.mds t
      have h7 : P[F2 | ℱ t] =ᵐ[P] 0 := by
        filter_upwards [h5, h6] with ω e5 e6
        rw [e5, e6]; simp
      rw [integral_congr_ae (ae_restrict_of_ae h7)]; simp
    have s4 : ∫ ω in E T t, F3 ω ∂P
        = ∫ ω in E T t, k * P[fun ω' => ‖ξ (t + 1) ω'‖ ^ 2 | ℱ t] ω ∂P := by
      rw [← setIntegral_condExp (ℱ.le t) hF3i hEt]
      have h7 : P[F3 | ℱ t] =ᵐ[P] fun ω => k * P[fun ω' => ‖ξ (t + 1) ω'‖ ^ 2 | ℱ t] ω :=
        condExp_smul (μ := P) k (fun ω' => ‖ξ (t + 1) ω'‖ ^ 2) (ℱ t)
      exact integral_congr_ae (ae_restrict_of_ae h7)
    have hCi : Integrable (fun ω => P[fun ω' => ‖ξ (t + 1) ω'‖ ^ 2 | ℱ t] ω) P := integrable_condExp
    have s5 : ∫ ω in E T t, Fs ω ∂P
        + ∫ ω in E T t, k * P[fun ω' => ‖ξ (t + 1) ω'‖ ^ 2 | ℱ t] ω ∂P
        ≤ ∫ ω in E T t, ((1 - lam₁ * c) * Vt t ω + k * (K * B)) ∂P := by
      rw [← integral_add hFsi.integrableOn (hCi.const_mul k).integrableOn]
      refine setIntegral_mono_ae_restrict (hFsi.add (hCi.const_mul k)).integrableOn
        (((hVti t).const_mul _).add (integrable_const _)).integrableOn ?_
      rw [EventuallyLE, ae_restrict_iff' (hEm0 T t)]
      filter_upwards [hgrow t] with ω hω hωE
      have hxe := hEin T t hTt ω hωE
      have hl : lam₁ * Vt t ω ≤ inner ℝ (gradient V (x t ω - xstar)) (R (x t ω)) :=
        hloc (x t ω) hxe
      have hxn : ‖x t ω‖ ≤ ε + ‖xstar‖ := by
        have := norm_sub_norm_le (x t ω) xstar
        linarith
      have hBb : 1 + ‖x t ω‖ ^ 2 ≤ B := by
        have := norm_nonneg (x t ω); simp only [hBdef]; nlinarith
      have hKB : K * (1 + ‖x t ω‖ ^ 2) ≤ K * B := mul_le_mul_of_nonneg_left hBb hK0
      have e9 : k * P[fun ω' => ‖ξ (t + 1) ω'‖ ^ 2 | ℱ t] ω + k * ‖R (x t ω)‖ ^ 2
          ≤ k * (K * B) := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hω.trans hKB) hk0
      have hcl : c * (lam₁ * Vt t ω) ≤ c * inner ℝ (gradient V (x t ω - xstar)) (R (x t ω)) :=
        mul_le_mul_of_nonneg_left hl hc.le
      simp only [hFsdef, Pi.add_apply]
      nlinarith
    have s6 : ∫ ω in E T t, ((1 - lam₁ * c) * Vt t ω + k * (K * B)) ∂P
        ≤ (1 - lam₁ * c) * ∫ ω in E T t, Vt t ω ∂P + k * (K * B) := by
      rw [integral_add ((hVti t).const_mul _).integrableOn (integrable_const _).integrableOn,
        integral_const_mul, setIntegral_const]
      have h1 : P.real (E T t) ≤ 1 := measureReal_le_one
      have h2 : 0 ≤ k * (K * B) := by positivity
      simp only [smul_eq_mul]; nlinarith
    have e10 : k * (K * B) = 2 * L * K * B * c ^ 2 := by simp only [hkdef]; ring
    rw [← e10]
    linarith
  set u : ℕ → ℕ → ℝ := fun T t => ∫ ω in E T t, Vt t ω ∂P with hudef
  have hu0 : ∀ T t, 0 ≤ u T t := fun T t =>
    setIntegral_nonneg (hEm0 T t) (fun ω _ => hVnn _)
  have hrec : ∀ T t, T ≤ t → u T (t + 1) ≤
      (1 - lam₁ * γ (t + 1)) * u T t + (2 * L * K * B) * γ (t + 1) ^ 2 := by
    intro T t hTt
    have h1 : u T (t + 1) ≤ ∫ ω in E T t, Vt (t + 1) ω ∂P :=
      setIntegral_mono_set (hVti (t + 1)).integrableOn (ae_of_all _ (fun ω => hVnn _))
        (HasSubset.Subset.eventuallyLE (hEsub T t))
    have h2 := hstep T t hTt
    simp only [hudef] at h1 ⊢
    linarith
  have hO : ∀ T, ∃ C : ℝ, ∀ᶠ t in atTop, u T t ≤ C * γ t := fun T =>
    chung γ (u T) lam₁ (2 * L * K * B) hlam₁ (by positivity) T h34.1 h34.2.2.2.1 h34.2.1
      (hu0 T) (hrec T)
  have hp0 : 0 < (1 + lam) / 2 := by linarith
  have hp1 : (1 + lam) / 2 ≤ 1 := by linarith
  have hpow : ∀ y : ℝ, 0 ≤ y → y ^ (1 + lam) = (y ^ 2) ^ ((1 + lam) / 2) := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; congr 1; push_cast; ring
  have hΔm : ∀ t, Measurable (fun ω => ‖x t ω - xstar‖) := fun t =>
    continuous_norm.measurable.comp (((hxm t).mono (ℱ.le t) le_rfl).sub measurable_const)
  have hΔsq : ∀ t, Integrable (fun ω => ‖x t ω - xstar‖ ^ 2) P := by
    intro t
    refine ((hVti t).const_mul α⁻¹).mono' ((hΔm t).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have := hVlow (x t ω - xstar)
    rw [le_inv_mul_iff₀ hα]; exact this
  have htan : ∀ t (s : ℝ), 0 < s → ∀ ω, ‖x t ω - xstar‖ ^ (1 + lam) ≤
      s ^ ((1 + lam) / 2 - 1) * ((1 + lam) / 2 * ‖x t ω - xstar‖ ^ 2 + (1 - (1 + lam) / 2) * s) := by
    intro t s hs ω
    rw [hpow _ (norm_nonneg _)]
    exact rpow_le_tangent _ s _ (by positivity) hs hp0 hp1
  have hfi : ∀ t, Integrable (fun ω => ‖x t ω - xstar‖ ^ (1 + lam)) P := by
    intro t
    refine ((((hΔsq t).const_mul ((1 + lam) / 2)).add (integrable_const ((1 - (1 + lam) / 2) * 1))).const_mul
      ((1 : ℝ) ^ ((1 + lam) / 2 - 1))).mono' ((hΔm t).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact htan t 1 one_pos ω
  have hJ : ∀ T t (s : ℝ), 0 < s → u T t ≤ α * s →
      ∫ ω in E T t, ‖x t ω - xstar‖ ^ (1 + lam) ∂P ≤ s ^ ((1 + lam) / 2) := by
    intro T t s hs hus
    have hy : ∫ ω in E T t, ‖x t ω - xstar‖ ^ 2 ∂P ≤ s := by
      have h1 : ∫ ω in E T t, α * ‖x t ω - xstar‖ ^ 2 ∂P ≤ u T t :=
        setIntegral_mono_on ((hΔsq t).const_mul α).integrableOn (hVti t).integrableOn (hEm0 T t)
          (fun ω _ => hVlow _)
      rw [integral_const_mul] at h1
      have h2 : α * ∫ ω in E T t, ‖x t ω - xstar‖ ^ 2 ∂P ≤ α * s := h1.trans hus
      exact le_of_mul_le_mul_left h2 hα
    have hint2 : Integrable (fun ω => s ^ ((1 + lam) / 2 - 1) *
        ((1 + lam) / 2 * ‖x t ω - xstar‖ ^ 2 + (1 - (1 + lam) / 2) * s)) P :=
      (((hΔsq t).const_mul _).add (integrable_const _)).const_mul _
    have h3 := setIntegral_mono_on (hfi t).integrableOn hint2.integrableOn (hEm0 T t)
      (fun ω _ => htan t s hs ω)
    rw [integral_const_mul, integral_add ((hΔsq t).const_mul _).integrableOn
      (integrable_const _).integrableOn, integral_const_mul, setIntegral_const] at h3
    have h4 : P.real (E T t) ≤ 1 := measureReal_le_one
    have h5 : 0 ≤ P.real (E T t) := measureReal_nonneg
    have h6 : 0 < s ^ ((1 + lam) / 2 - 1) := Real.rpow_pos_of_pos hs _
    have h7 : (1 + lam) / 2 * ∫ ω in E T t, ‖x t ω - xstar‖ ^ 2 ∂P
        + P.real (E T t) • ((1 - (1 + lam) / 2) * s) ≤ s := by
      simp only [smul_eq_mul]
      have h8 : P.real (E T t) * ((1 - (1 + lam) / 2) * s) ≤ (1 - (1 + lam) / 2) * s := by
        have : 0 ≤ (1 - (1 + lam) / 2) * s := by
          apply mul_nonneg _ hs.le; linarith
        nlinarith
      have h9 : (1 + lam) / 2 * ∫ ω in E T t, ‖x t ω - xstar‖ ^ 2 ∂P ≤ (1 + lam) / 2 * s :=
        mul_le_mul_of_nonneg_left hy hp0.le
      linarith
    have h10 : s ^ ((1 + lam) / 2) = s ^ ((1 + lam) / 2 - 1) * s := by
      conv_lhs => rw [show (1 + lam) / 2 = ((1 + lam) / 2 - 1) + 1 by ring]
      rw [Real.rpow_add hs, Real.rpow_one]
    rw [h10]
    exact h3.trans (mul_le_mul_of_nonneg_left h7 h6.le)
  set Z : ℕ → ℕ → Ω → ℝ := fun T t => (E T t).indicator
    (fun ω => ‖x t ω - xstar‖ ^ (1 + lam) * ((t + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) with hZdef
  have hZnn : ∀ T t ω, 0 ≤ Z T t ω := by
    intro T t ω
    simp only [hZdef]
    exact Set.indicator_nonneg (fun ω _ => by positivity) ω
  have hZi : ∀ T t, Integrable (Z T t) P := fun T t =>
    ((hfi t).mul_const _).indicator (hEm0 T t)
  have hZint : ∀ T t, ∫ ω, Z T t ω ∂P =
      (∫ ω in E T t, ‖x t ω - xstar‖ ^ (1 + lam) ∂P) * ((t + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro T t
    simp only [hZdef]
    rw [integral_indicator (hEm0 T t), integral_mul_const]
  have hgs : Summable (fun t : ℕ => γ t ^ ((1 + lam) / 2) * ((t : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
    (summable_nat_add_iff 1).1 h34.2.2.1
  have hZs : ∀ T, Summable (fun t => ∫ ω, Z T t ω ∂P) := by
    intro T
    obtain ⟨C, hC⟩ := hO T
    set C' := max C 1 with hC'
    have hC'0 : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
    refine Summable.of_norm_bounded_eventually (hgs.mul_left ((C' / α) ^ ((1 + lam) / 2))) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hC, eventually_ge_atTop 1] with t ht ht1
    have hγt := h34.1 t ht1
    rw [Real.norm_of_nonneg (integral_nonneg (hZnn T t)), hZint]
    have hs : 0 < C' / α * γ t := by positivity
    have hus : u T t ≤ α * (C' / α * γ t) := by
      have : C * γ t ≤ C' * γ t := mul_le_mul_of_nonneg_right (le_max_left _ _) hγt.le
      have e : α * (C' / α * γ t) = C' * γ t := by field_simp
      linarith
    have h1 := hJ T t _ hs hus
    rw [Real.mul_rpow (by positivity) hγt.le] at h1
    have hw : ((t + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((t : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by exact_mod_cast ht1) (by push_cast; linarith) (by norm_num)
    have hw0 : 0 ≤ ((t + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have hI0 : 0 ≤ ∫ ω in E T t, ‖x t ω - xstar‖ ^ (1 + lam) ∂P :=
      setIntegral_nonneg (hEm0 T t) (fun ω _ => by positivity)
    have hb0 : 0 ≤ (C' / α) ^ ((1 + lam) / 2) * γ t ^ ((1 + lam) / 2) := by positivity
    calc (∫ ω in E T t, ‖x t ω - xstar‖ ^ (1 + lam) ∂P) * ((t + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ ((C' / α) ^ ((1 + lam) / 2) * γ t ^ ((1 + lam) / 2)) * ((t : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul h1 hw hw0 hb0
      _ = _ := by ring
  have hZas : ∀ T, ∀ᵐ ω ∂P, Summable (fun t => Z T t ω) := fun T =>
    ae_summable_of_summable_integral P (Z T) (hZnn T) (hZi T) (hZs T)
  filter_upwards [hconv', ae_all_iff.2 hZas] with ω hω hZ
  have hev : ∀ᶠ t in atTop, ‖x t ω - xstar‖ ≤ ε := by
    have h1 := tendsto_iff_norm_sub_tendsto_zero.1 hω
    exact h1.eventually (Iic_mem_nhds hε)
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  refine (summable_nat_add_iff T).1 (((summable_nat_add_iff T).2 (hZ T)).congr (fun t => ?_))
  have hmem : ω ∈ E T (t + T) := fun s hs => hT s (Finset.mem_Icc.1 hs).1
  simp only [hZdef]
  rw [Set.indicator_of_mem hmem]
end PJ_F2
open PolyakJuditsky.Averaging in
theorem solution {N : ℕ} {Ω : Type*} {m0 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    (x₀ xstar : EuclideanSpace ℝ (Fin N)) (γ : ℕ → ℝ)
    (R : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (ξ ξ0 : ℕ → Ω → EuclideanSpace ℝ (Fin N)) (V : EuclideanSpace ℝ (Fin N) → ℝ)
    (G S : Matrix (Fin N) (Fin N) ℝ) (lam : ℝ)
    (hR : Continuous R) (h31 : LyapunovAssumption R xstar V)
    (h32 : LinearizationAssumption R xstar G lam)
    (h33 : NoiseAssumption P ℱ x₀ γ R ξ ξ0 xstar S) (h34 : StepAssumption γ lam) :
    ∀ᵐ ω ∂P, Summable (fun t : ℕ => ‖saIterate x₀ γ R ξ t ω - xstar‖ ^ (1 + lam) *
      ((t + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
  PJ_F2.main P ℱ x₀ xstar γ R ξ ξ0 V G S lam hR h31 h32 h33 h34
