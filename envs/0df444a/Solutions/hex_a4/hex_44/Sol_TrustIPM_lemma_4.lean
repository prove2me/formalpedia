-- Prove2me | solution 1 for TrustIPM.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T16:22:27.814481+00:00
-- url     : https://prove2.me/submissions/eabc8512-ab86-42a8-bac5-5a1e9996f6ab

import Mathlib
import Definitions.hex_9c.hex_9a.Def_TrustIPM_HasLipDerivOn

open TrustIPM

private lemma taylor1_on_Icc (g : ℝ → ℝ) (L₁ t : ℝ) (ht : 0 ≤ t)
    (hdiff0 : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ g s)
    (hlip1 : HasLipDerivOn 1 L₁ g (Set.Icc 0 t)) :
    |g 0 + t * deriv g 0 - g t| ≤ L₁ * t ^ 2 / 2 := by
  let R : ℝ → ℝ := fun s => g 0 + s * deriv g 0 - g s
  let B : ℝ → ℝ := fun s => L₁ * s ^ 2 / 2
  have hRderiv : ∀ s ∈ Set.Icc 0 t, HasDerivAt R (deriv g 0 - deriv g s) s := by
    intro s hs
    have h1 : HasDerivAt (fun u : ℝ => g 0 + u * deriv g 0) (0 + 1 * deriv g 0) s :=
      (hasDerivAt_const s (g 0)).add ((hasDerivAt_id s).mul_const (deriv g 0))
    have h2 : HasDerivAt g (deriv g s) s := (hdiff0 s hs).hasDerivAt
    simpa [R] using h1.fun_sub h2
  have hBderiv : ∀ s : ℝ, HasDerivAt B (L₁ * s) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => L₁ * (u ^ 2 / 2)) (L₁ * (2 * s / 2)) s := by
      simpa using ((hasDerivAt_pow 2 s).div_const 2).const_mul L₁
    have hfun : B = (fun u : ℝ => L₁ * (u ^ 2 / 2)) := by ext u; simp only [B]; ring
    rw [hfun]
    convert h1 using 1
    ring
  have hRdiffOn : DifferentiableOn ℝ R (Set.Icc 0 t) :=
    fun s hs => (hRderiv s hs).differentiableAt.differentiableWithinAt
  have hBdiffOn : DifferentiableOn ℝ B (Set.Icc 0 t) :=
    fun s _ => (hBderiv s).differentiableAt.differentiableWithinAt
  have hR'bound : ∀ s ∈ Set.Icc 0 t, |deriv g 0 - deriv g s| ≤ L₁ * s := by
    intro s hs
    have hsub : Set.Icc 0 s ⊆ Set.Icc 0 t := Set.Icc_subset_Icc_right hs.2
    have h := hlip1 0 s hs.1 hsub
    simp only [iteratedDeriv_one, zero_sub, abs_neg, abs_of_nonneg hs.1] at h
    exact h
  have hmono_sub : MonotoneOn (fun s => B s - R s) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact (hBdiffOn.sub hRdiffOn).continuousOn
    · exact (hBdiffOn.sub hRdiffOn).mono interior_subset
    · intro s hs
      have hs' : s ∈ Set.Icc 0 t := interior_subset hs
      have hd : deriv (fun u => B u - R u) s = L₁ * s - (deriv g 0 - deriv g s) :=
        ((hBderiv s).sub (hRderiv s hs')).deriv
      rw [hd]
      linarith [(abs_le.mp (hR'bound s hs')).2]
  have hmono_add : MonotoneOn (fun s => B s + R s) (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · exact (hBdiffOn.add hRdiffOn).continuousOn
    · exact (hBdiffOn.add hRdiffOn).mono interior_subset
    · intro s hs
      have hs' : s ∈ Set.Icc 0 t := interior_subset hs
      have hd : deriv (fun u => B u + R u) s = L₁ * s + (deriv g 0 - deriv g s) :=
        ((hBderiv s).add (hRderiv s hs')).deriv
      rw [hd]
      linarith [(abs_le.mp (hR'bound s hs')).1]
  have h1 := hmono_sub (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have h2 := hmono_add (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have hB0 : B 0 = 0 := by simp [B]
  have hR0 : R 0 = 0 := by simp [R]
  dsimp only at h1 h2
  rw [hB0, hR0, sub_zero] at h1
  rw [hB0, hR0, add_zero] at h2
  dsimp only [B, R] at h1 h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_deriv_le_of_lip_left (f : ℝ → ℝ) (L θ : ℝ) (hθ : 0 < θ)
    (hdiff : DifferentiableAt ℝ f θ)
    (hlip : ∀ t ∈ Set.Icc 0 θ, |f t - f θ| ≤ L * |t - θ|) :
    |deriv f θ| ≤ L := by
  have htd : Filter.Tendsto (slope f θ) (nhdsWithin θ (Set.Iio θ)) (nhds (deriv f θ)) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt
    exact h1.mono_left (nhdsWithin_mono θ (fun t ht => ne_of_lt ht))
  have htd_abs : Filter.Tendsto (fun t => |slope f θ t|) (nhdsWithin θ (Set.Iio θ))
      (nhds |deriv f θ|) := htd.abs
  have hmem : Set.Ioo 0 θ ∈ nhdsWithin θ (Set.Iio θ) := Ioo_mem_nhdsLT hθ
  have hev : ∀ᶠ t in nhdsWithin θ (Set.Iio θ), |slope f θ t| ≤ L := by
    filter_upwards [hmem] with t ht
    rw [slope_def_field, abs_div]
    have hpos : 0 < |t - θ| := abs_pos.mpr (sub_ne_zero.mpr (ne_of_lt ht.2))
    rw [div_le_iff₀ hpos]
    exact hlip t ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  exact le_of_tendsto htd_abs hev

private lemma deriv_log_comp_eventuallyEq (g : ℝ → ℝ) (t : ℝ)
    (hcont : ContinuousAt g t) (hgt : 0 < g t) :
    deriv (fun s => Real.log (g s)) =ᶠ[nhds t] fun s => deriv g s / g s := by
  have hopen : {s : ℝ | 0 < g s} ∈ nhds t := hcont.eventually (Ioi_mem_nhds hgt)
  obtain ⟨U, hUsub, hUopen, htU⟩ := mem_nhds_iff.mp hopen
  filter_upwards [hUopen.mem_nhds htU] with s hs
  have hgs : 0 < g s := hUsub hs
  by_cases hd : DifferentiableAt ℝ g s
  · exact (hd.hasDerivAt.log (ne_of_gt hgs)).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun u => Real.log (g u)) s := by
      intro hlog
      apply hd
      have hexp : DifferentiableAt ℝ (fun u => Real.exp (Real.log (g u))) s :=
        (Real.differentiableAt_exp).comp s hlog
      have heq : (fun u => Real.exp (Real.log (g u))) =ᶠ[nhds s] g := by
        filter_upwards [hUopen.mem_nhds hs] with u hu
        exact Real.exp_log (hUsub hu)
      exact hexp.congr_of_eventuallyEq heq.symm
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd, zero_div]

private lemma iteratedDeriv_three_log_eq (g : ℝ → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hpos : ∀ t ∈ Set.Icc 0 θ, 0 < g t)
    (hdiff : ∀ k ≤ 2, ∀ t ∈ Set.Icc 0 θ, DifferentiableAt ℝ (iteratedDeriv k g) t)
    (hw : DifferentiableAt ℝ (iteratedDeriv 2 (fun t => Real.log (g t))) θ) :
    iteratedDeriv 3 (fun t => Real.log (g t)) θ =
      iteratedDeriv 3 g θ / g θ - 3 * deriv g θ * iteratedDeriv 2 g θ / (g θ) ^ 2 +
        2 * (deriv g θ) ^ 3 / (g θ) ^ 3 := by
  let F : ℝ → ℝ := fun t => iteratedDeriv 2 g t / g t - (deriv g t) ^ 2 / (g t) ^ 2
  have hEqOn : Set.EqOn (iteratedDeriv 2 (fun t => Real.log (g t))) F (Set.Ioc 0 θ) := by
    intro t ht
    have ht' : t ∈ Set.Icc 0 θ := ⟨le_of_lt ht.1, ht.2⟩
    have hd0 : DifferentiableAt ℝ g t := by simpa [iteratedDeriv_zero] using hdiff 0 (by omega) t ht'
    have hd1 : DifferentiableAt ℝ (deriv g) t := by
      simpa [iteratedDeriv_one] using hdiff 1 (by omega) t ht'
    have hev := deriv_log_comp_eventuallyEq g t hd0.continuousAt (hpos t ht')
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have hq : HasDerivAt (fun s => deriv g s / g s)
        ((deriv (deriv g) t * g t - deriv g t * deriv g t) / (g t) ^ 2) t :=
      hd1.hasDerivAt.div hd0.hasDerivAt (ne_of_gt (hpos t ht'))
    rw [hq.deriv]
    have hgt : g t ≠ 0 := ne_of_gt (hpos t ht')
    simp only [F, iteratedDeriv_succ, iteratedDeriv_zero]
    field_simp [hgt]
  have hθ' : θ ∈ Set.Icc 0 θ := ⟨le_of_lt hθ, le_rfl⟩
  have hg0 : HasDerivAt g (deriv g θ) θ := by
    have := hdiff 0 (by omega) θ hθ'
    simp only [iteratedDeriv_zero] at this
    exact this.hasDerivAt
  have hg1 : HasDerivAt (deriv g) (iteratedDeriv 2 g θ) θ := by
    have := hdiff 1 (by omega) θ hθ'
    simp only [iteratedDeriv_one] at this
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact this.hasDerivAt
  have hg2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g θ) θ := by
    have := hdiff 2 (by omega) θ hθ'
    have h3 : iteratedDeriv 3 g θ = deriv (iteratedDeriv 2 g) θ := by rw [iteratedDeriv_succ]
    rw [h3]
    exact this.hasDerivAt
  have hgt : g θ ≠ 0 := ne_of_gt (hpos θ hθ')
  have hFderiv : HasDerivAt F
      (iteratedDeriv 3 g θ / g θ - 3 * deriv g θ * iteratedDeriv 2 g θ / (g θ) ^ 2 +
        2 * (deriv g θ) ^ 3 / (g θ) ^ 3) θ := by
    have h1 : HasDerivAt (fun t => iteratedDeriv 2 g t / g t)
        ((iteratedDeriv 3 g θ * g θ - iteratedDeriv 2 g θ * deriv g θ) / (g θ) ^ 2) θ :=
      hg2.div hg0 hgt
    have h2a : HasDerivAt (fun t => (deriv g t) ^ 2) (2 * deriv g θ * iteratedDeriv 2 g θ) θ := by
      simpa [mul_assoc] using hg1.fun_pow 2
    have h2b : HasDerivAt (fun t => (g t) ^ 2) (2 * g θ * deriv g θ) θ := by
      simpa [mul_assoc] using hg0.fun_pow 2
    have h2 : HasDerivAt (fun t => (deriv g t) ^ 2 / (g t) ^ 2)
        (((2 * deriv g θ * iteratedDeriv 2 g θ) * (g θ) ^ 2 -
            (deriv g θ) ^ 2 * (2 * g θ * deriv g θ)) / ((g θ) ^ 2) ^ 2) θ :=
      h2a.div h2b (pow_ne_zero 2 hgt)
    have hsub : HasDerivAt F
        ((iteratedDeriv 3 g θ * g θ - iteratedDeriv 2 g θ * deriv g θ) / (g θ) ^ 2 -
          ((2 * deriv g θ * iteratedDeriv 2 g θ) * (g θ) ^ 2 -
            (deriv g θ) ^ 2 * (2 * g θ * deriv g θ)) / ((g θ) ^ 2) ^ 2) θ :=
      h1.fun_sub h2
    convert hsub using 1
    field_simp [hgt]
    ring
  have hw_within : HasDerivWithinAt F (iteratedDeriv 3 (fun t => Real.log (g t)) θ) (Set.Ioc 0 θ) θ := by
    have h3 : iteratedDeriv 3 (fun t => Real.log (g t)) θ =
        deriv (iteratedDeriv 2 (fun t => Real.log (g t))) θ := by rw [iteratedDeriv_succ]
    have h1 : HasDerivWithinAt (iteratedDeriv 2 (fun t => Real.log (g t)))
        (iteratedDeriv 3 (fun t => Real.log (g t)) θ) (Set.Ioc 0 θ) θ := by
      rw [h3]
      exact hw.hasDerivAt.hasDerivWithinAt
    exact h1.congr hEqOn.symm (hEqOn (Set.right_mem_Ioc.mpr hθ)).symm
  have huniq : UniqueDiffWithinAt ℝ (Set.Ioc 0 θ) θ :=
    (uniqueDiffOn_Ioc 0 θ).uniqueDiffWithinAt (Set.right_mem_Ioc.mpr hθ)
  rw [← hw_within.derivWithin huniq, hFderiv.hasDerivWithinAt.derivWithin huniq]

theorem solution (g : ℝ → ℝ) (L₁ L₂ θ β : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hθ : 0 ≤ θ)
    (hdiff : ∀ k ≤ 2, ∀ t ∈ Set.Icc 0 θ, DifferentiableAt ℝ (iteratedDeriv k g) t)
    (hlip1 : HasLipDerivOn 1 L₁ g (Set.Icc 0 θ)) (hlip2 : HasLipDerivOn 2 L₂ g (Set.Icc 0 θ))
    (hg0 : 0 < g 0) (hβ : 0 < β) (hβ' : β ≤ 1 / 4)
    (hcond : |θ * deriv g 0| / g 0 + L₁ * θ ^ 2 / g 0 ≤ β) :
    (3 / 4 ≤ g θ / g 0 ∧ g θ / g 0 ≤ 4 / 3) ∧
      θ ^ 3 * |iteratedDeriv 3 (fun t => Real.log (g t)) θ| ≤
        (2 * L₂ * θ ^ 3 + 8 * L₁ * θ ^ 2 * β) / g 0 + 5 * β ^ 3 := by
  have hratio : ∀ t ∈ Set.Icc 0 θ, 3 / 4 ≤ g t / g 0 ∧ g t / g 0 ≤ 4 / 3 := by
    intro t ht
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 θ := Set.Icc_subset_Icc_right ht.2
    have hdiff0 : ∀ s ∈ Set.Icc 0 t, DifferentiableAt ℝ g s := fun s hs => by
      simpa [iteratedDeriv_zero] using hdiff 0 (by omega) s (hsub hs)
    have hlip1t : HasLipDerivOn 1 L₁ g (Set.Icc 0 t) :=
      fun θ₁ θ₂ hle hs => hlip1 θ₁ θ₂ hle (hs.trans hsub)
    have htay := taylor1_on_Icc g L₁ t ht.1 hdiff0 hlip1t
    have hdiff_g : |g t - g 0| ≤ |t * deriv g 0| + L₁ * t ^ 2 / 2 := by
      have h1 : g t - g 0 = t * deriv g 0 - (g 0 + t * deriv g 0 - g t) := by ring
      rw [h1]
      linarith [abs_sub (t * deriv g 0) (g 0 + t * deriv g 0 - g t)]
    have ht_mul : |t * deriv g 0| ≤ |θ * deriv g 0| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg hθ]
      exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    have ht_sq : L₁ * t ^ 2 / 2 ≤ L₁ * θ ^ 2 := by
      have : t ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ ht.1 ht.2 2
      nlinarith
    have hbound : |g t - g 0| / g 0 ≤ 1 / 4 := by
      have h1 : |g t - g 0| / g 0 ≤ |θ * deriv g 0| / g 0 + L₁ * θ ^ 2 / g 0 := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hg0)
      linarith
    have hbound' : |g t / g 0 - 1| ≤ 1 / 4 := by
      have heq : g t / g 0 - 1 = (g t - g 0) / g 0 := by field_simp [ne_of_gt hg0]
      rw [heq, abs_div, abs_of_pos hg0]
      exact hbound
    have habs := abs_le.mp hbound'
    constructor <;> linarith
  refine ⟨hratio θ ⟨hθ, le_rfl⟩, ?_⟩
  rcases eq_or_lt_of_le hθ with rfl | hθpos
  · simp only [zero_pow (by norm_num : 3 ≠ 0), zero_mul, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero, add_zero, zero_div, zero_add]
    positivity
  · by_cases hw : DifferentiableAt ℝ (iteratedDeriv 2 (fun t => Real.log (g t))) θ
    · have hpos : ∀ t ∈ Set.Icc 0 θ, 0 < g t := by
        intro t ht
        have h34 := (hratio t ht).1
        have : 3 / 4 * g 0 ≤ g t := (le_div_iff₀ hg0).mp h34
        linarith
      have heq := iteratedDeriv_three_log_eq g θ hθpos hpos hdiff hw
      have hθmem : θ ∈ Set.Icc 0 θ := ⟨hθ, le_rfl⟩
      have hlip1' : ∀ t ∈ Set.Icc 0 θ, |deriv g t - deriv g θ| ≤ L₁ * |t - θ| := by
        intro t ht
        have h := hlip1 t θ ht.2 (Set.Icc_subset_Icc ht.1 le_rfl)
        simpa [iteratedDeriv_one] using h
      have hlip2' : ∀ t ∈ Set.Icc 0 θ,
          |iteratedDeriv 2 g t - iteratedDeriv 2 g θ| ≤ L₂ * |t - θ| := by
        intro t ht
        exact hlip2 t θ ht.2 (Set.Icc_subset_Icc ht.1 le_rfl)
      have hg2_bound : |iteratedDeriv 2 g θ| ≤ L₁ := by
        have hd1 : DifferentiableAt ℝ (deriv g) θ := by
          simpa [iteratedDeriv_one] using hdiff 1 (by omega) θ hθmem
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        exact abs_deriv_le_of_lip_left (deriv g) L₁ θ hθpos hd1 hlip1'
      have hg3_bound : |iteratedDeriv 3 g θ| ≤ L₂ := by
        have hd2 : DifferentiableAt ℝ (iteratedDeriv 2 g) θ := hdiff 2 (by omega) θ hθmem
        rw [iteratedDeriv_succ]
        exact abs_deriv_le_of_lip_left (iteratedDeriv 2 g) L₂ θ hθpos hd2 hlip2'
      have hg1_bound : θ * |deriv g θ| ≤ β * g 0 := by
        have h1 := hlip1 0 θ hθ Set.Subset.rfl
        simp only [iteratedDeriv_one, zero_sub, abs_neg, abs_of_nonneg hθ] at h1
        have h2 : |deriv g θ| ≤ |deriv g 0| + L₁ * θ := by
          have : deriv g θ = deriv g 0 - (deriv g 0 - deriv g θ) := by ring
          rw [this]
          linarith [abs_sub (deriv g 0) (deriv g 0 - deriv g θ)]
        have h3 : θ * |deriv g θ| ≤ |θ * deriv g 0| + L₁ * θ ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_left h2 hθ
          rw [abs_mul, abs_of_nonneg hθ]
          nlinarith
        have hcond' : (|θ * deriv g 0| + L₁ * θ ^ 2) / g 0 ≤ β := by
          rwa [add_div]
        have h4 : |θ * deriv g 0| + L₁ * θ ^ 2 ≤ β * g 0 := (div_le_iff₀ hg0).mp hcond'
        linarith
      have hgθ_lb : 3 / 4 * g 0 ≤ g θ := (le_div_iff₀ hg0).mp (hratio θ hθmem).1
      have hgθ_pos : 0 < g θ := by linarith
      have hinv : (g θ)⁻¹ ≤ (4 / 3) * (g 0)⁻¹ := by
        have h1 : (g θ)⁻¹ ≤ (3 / 4 * g 0)⁻¹ := inv_anti₀ (by positivity) hgθ_lb
        simpa [mul_inv, inv_div, mul_comm] using h1
      rw [heq]
      have htri : |iteratedDeriv 3 g θ / g θ - 3 * deriv g θ * iteratedDeriv 2 g θ / (g θ) ^ 2 +
            2 * (deriv g θ) ^ 3 / (g θ) ^ 3| ≤
          |iteratedDeriv 3 g θ| / g θ +
            3 * |deriv g θ| * |iteratedDeriv 2 g θ| / (g θ) ^ 2 +
            2 * |deriv g θ| ^ 3 / (g θ) ^ 3 := by
        have h1 := abs_add_le
          (iteratedDeriv 3 g θ / g θ - 3 * deriv g θ * iteratedDeriv 2 g θ / (g θ) ^ 2)
          (2 * (deriv g θ) ^ 3 / (g θ) ^ 3)
        have h2 := abs_sub
          (iteratedDeriv 3 g θ / g θ)
          (3 * deriv g θ * iteratedDeriv 2 g θ / (g θ) ^ 2)
        have ha : |iteratedDeriv 3 g θ / g θ| = |iteratedDeriv 3 g θ| / g θ := by
          rw [abs_div, abs_of_pos hgθ_pos]
        have hb : |3 * deriv g θ * iteratedDeriv 2 g θ / (g θ) ^ 2| =
            3 * |deriv g θ| * |iteratedDeriv 2 g θ| / (g θ) ^ 2 := by
          rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_pos (sq_pos_of_pos hgθ_pos)]
        have hc : |2 * (deriv g θ) ^ 3 / (g θ) ^ 3| = 2 * |deriv g θ| ^ 3 / (g θ) ^ 3 := by
          rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow,
            abs_of_pos (pow_pos hgθ_pos 3)]
        linarith
      have hmul_tri := mul_le_mul_of_nonneg_left htri (pow_nonneg hθ 3)
      have ht1 : θ ^ 3 * (|iteratedDeriv 3 g θ| / g θ) ≤ 2 * L₂ * θ ^ 3 / g 0 := by
        have h1 : θ ^ 3 * |iteratedDeriv 3 g θ| ≤ L₂ * θ ^ 3 := by
          nlinarith [pow_nonneg hθ 3]
        have h2 : θ ^ 3 * (|iteratedDeriv 3 g θ| / g θ) = (θ ^ 3 * |iteratedDeriv 3 g θ|) * (g θ)⁻¹ := by
          ring
        rw [h2]
        have h3 : (θ ^ 3 * |iteratedDeriv 3 g θ|) * (g θ)⁻¹ ≤
            (L₂ * θ ^ 3) * ((4 / 3) * (g 0)⁻¹) :=
          mul_le_mul h1 hinv (inv_nonneg.mpr (le_of_lt hgθ_pos)) (by positivity)
        have h4 : (L₂ * θ ^ 3) * ((4 / 3) * (g 0)⁻¹) ≤ 2 * L₂ * θ ^ 3 / g 0 := by
          have hpos : 0 ≤ L₂ * θ ^ 3 * (g 0)⁻¹ := by positivity
          have ha : (L₂ * θ ^ 3) * ((4 / 3) * (g 0)⁻¹) = (4 / 3) * (L₂ * θ ^ 3 * (g 0)⁻¹) := by ring
          have hb : 2 * L₂ * θ ^ 3 / g 0 = 2 * (L₂ * θ ^ 3 * (g 0)⁻¹) := by ring
          linarith
        linarith
      have ht2 : θ ^ 3 * (3 * |deriv g θ| * |iteratedDeriv 2 g θ| / (g θ) ^ 2) ≤
          8 * L₁ * θ ^ 2 * β / g 0 := by
        have h1 : θ ^ 3 * (3 * |deriv g θ| * |iteratedDeriv 2 g θ| / (g θ) ^ 2) =
            3 * θ ^ 2 * (θ * |deriv g θ|) * |iteratedDeriv 2 g θ| * ((g θ)⁻¹) ^ 2 := by
          field_simp [ne_of_gt hgθ_pos]
        rw [h1]
        have h2 : 3 * θ ^ 2 * (θ * |deriv g θ|) * |iteratedDeriv 2 g θ| ≤
            3 * θ ^ 2 * (β * g 0) * L₁ := by
          have ha : 0 ≤ 3 * θ ^ 2 := by positivity
          have hb : 3 * θ ^ 2 * (θ * |deriv g θ|) ≤ 3 * θ ^ 2 * (β * g 0) :=
            mul_le_mul_of_nonneg_left hg1_bound ha
          exact mul_le_mul hb hg2_bound (abs_nonneg _) (by positivity)
        have hinv2 : ((g θ)⁻¹) ^ 2 ≤ ((4 / 3) * (g 0)⁻¹) ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hgθ_pos)) hinv 2
        have h3 : 3 * θ ^ 2 * (θ * |deriv g θ|) * |iteratedDeriv 2 g θ| * ((g θ)⁻¹) ^ 2 ≤
            (3 * θ ^ 2 * (β * g 0) * L₁) * ((4 / 3) * (g 0)⁻¹) ^ 2 :=
          mul_le_mul h2 hinv2 (sq_nonneg _) (by positivity)
        have h4 : (3 * θ ^ 2 * (β * g 0) * L₁) * ((4 / 3) * (g 0)⁻¹) ^ 2 =
            (16 / 3) * (L₁ * θ ^ 2 * β / g 0) := by
          field_simp [ne_of_gt hg0]
          ring
        have h5 : (16 / 3) * (L₁ * θ ^ 2 * β / g 0) ≤ 8 * L₁ * θ ^ 2 * β / g 0 := by
          have hpos : 0 ≤ L₁ * θ ^ 2 * β / g 0 := by positivity
          have hb : 8 * L₁ * θ ^ 2 * β / g 0 = 8 * (L₁ * θ ^ 2 * β / g 0) := by ring
          linarith
        linarith
      have ht3 : θ ^ 3 * (2 * |deriv g θ| ^ 3 / (g θ) ^ 3) ≤ 5 * β ^ 3 := by
        have h1 : θ ^ 3 * (2 * |deriv g θ| ^ 3 / (g θ) ^ 3) =
            2 * (θ * |deriv g θ|) ^ 3 * ((g θ)⁻¹) ^ 3 := by
          field_simp [ne_of_gt hgθ_pos]
        rw [h1]
        have h2 : (θ * |deriv g θ|) ^ 3 ≤ (β * g 0) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hg1_bound 3
        have hinv3 : ((g θ)⁻¹) ^ 3 ≤ ((4 / 3) * (g 0)⁻¹) ^ 3 :=
          pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt hgθ_pos)) hinv 3
        have h3 : 2 * (θ * |deriv g θ|) ^ 3 * ((g θ)⁻¹) ^ 3 ≤
            2 * (β * g 0) ^ 3 * ((4 / 3) * (g 0)⁻¹) ^ 3 :=
          mul_le_mul (by linarith) hinv3 (pow_nonneg (inv_nonneg.mpr (le_of_lt hgθ_pos)) 3)
            (by positivity)
        have h4 : 2 * (β * g 0) ^ 3 * ((4 / 3) * (g 0)⁻¹) ^ 3 = (128 / 27) * β ^ 3 := by
          field_simp [ne_of_gt hg0]
          ring
        have h5 : (128 / 27) * β ^ 3 ≤ 5 * β ^ 3 := by
          have : 0 ≤ β ^ 3 := by positivity
          linarith
        linarith
      rw [add_div]
      linarith
    · rw [iteratedDeriv_succ, deriv_zero_of_not_differentiableAt hw, abs_zero, mul_zero]
      positivity
