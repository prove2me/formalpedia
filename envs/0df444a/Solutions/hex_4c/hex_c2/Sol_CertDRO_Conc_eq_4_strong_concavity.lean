-- Prove2me | solution 1 for CertDRO.Conc.eq_4_strong_concavity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:46:17.274403+00:00
-- url     : https://prove2.me/submissions/81687c90-e1d7-4613-a571-ba048af91123

import Definitions.hex_df.hex_8e.Def_CertDRO_Conc_model

lemma certdro_eq4_descent {m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (hZ : Convex ℝ Z)
    (f : CertDRO.SGD.Data m → ℝ) (G : CertDRO.SGD.Data m → CertDRO.SGD.Data m) (L : ℝ)
    (hgrad : ∀ z ∈ Z, HasGradientAt f (G z) z)
    (hlip : ∀ z ∈ Z, ∀ z' ∈ Z, ‖G z - G z'‖ ≤ L * ‖z - z'‖)
    (p x : CertDRO.SGD.Data m) (hp : p ∈ Z) (hx : x ∈ Z) :
    f x - f p - inner ℝ (G p) (x - p) ≤ L / 2 * ‖x - p‖ ^ 2 := by
  set v := x - p with hv
  have hq : ∀ t ∈ Set.Icc (0:ℝ) 1, p + t • v ∈ Z := by
    intro t ht
    have := hZ.add_smul_sub_mem hp hx ht
    simpa [hv] using this
  let φ : ℝ → ℝ := fun t => f (p + t • v) - t * inner ℝ (G p) v - L / 2 * t ^ 2 * ‖v‖ ^ 2
  have hφ : ∀ t ∈ Set.Icc (0:ℝ) 1, HasDerivAt φ
      (inner ℝ (G (p + t • v)) v - inner ℝ (G p) v - L * t * ‖v‖ ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => p + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add p
    have h2 := (hgrad _ (hq t ht)).hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun s : ℝ => s * inner ℝ (G p) v) (inner ℝ (G p) v) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (G p) v)
    have h4 : HasDerivAt (fun s : ℝ => L / 2 * s ^ 2 * ‖v‖ ^ 2) (L * t * ‖v‖ ^ 2) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖v‖ ^ 2)
      refine this.congr_deriv ?_
      push_cast; ring
    exact ((h2.sub h3).sub h4).congr_deriv (by simp [InnerProductSpace.toDual_apply_apply])
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t ht => (hφ t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hφ t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht' := Set.Ioo_subset_Icc_self ht
      rw [(hφ t ht').deriv]
      have hL := hlip _ (hq t ht') p hp
      have hn : ‖p + t • v - p‖ = t * ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht'.1]
      rw [hn] at hL
      have hc : inner ℝ (G (p + t • v)) v - inner ℝ (G p) v ≤ ‖G (p + t • v) - G p‖ * ‖v‖ := by
        rw [← inner_sub_left]; exact real_inner_le_norm _ _
      have := mul_le_mul_of_nonneg_right hL (norm_nonneg v)
      nlinarith
  have h01 := hanti (Set.left_mem_Icc.2 zero_le_one) (Set.right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [φ, zero_smul, add_zero, one_smul, zero_mul, one_mul, one_pow] at h01
  have : p + v = x := by simp [hv]
  rw [this] at h01
  norm_num at h01
  linarith

theorem solution {d m : ℕ} (Z : Set (CertDRO.SGD.Data m)) (hZ : Convex ℝ Z)
    (ℓ : CertDRO.SGD.Param d → CertDRO.SGD.Data m → ℝ) (gz : CertDRO.SGD.Param d → CertDRO.SGD.Data m → CertDRO.SGD.Data m) (c : CertDRO.SGD.Data m → CertDRO.SGD.Data m → ℝ)
    (θ : CertDRO.SGD.Param d) (z₀ : CertDRO.SGD.Data m) (Lzz γ : ℝ)
    (hgrad : ∀ z ∈ Z, HasGradientAt (fun z' => ℓ θ z') (gz θ z) z)
    (hlip : ∀ z ∈ Z, ∀ z' ∈ Z, ‖gz θ z - gz θ z'‖ ≤ Lzz * ‖z - z'‖)
    (hc : StrongConvexOn Z 1 (fun z => c z z₀))
    (hγ : Lzz ≤ γ) :
    StrongConcaveOn Z (γ - Lzz) (fun z => ℓ θ z - γ * c z z₀) := by
  refine ⟨hZ, ?_⟩
  intro x hx y hy a b ha hb hab
  set p := a • x + b • y with hpdef
  have hp : p ∈ Z := hZ hx hy ha hb hab
  have hcx := hc.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hcx ⊢
  set w := x - y with hw
  have hxp : x - p = b • w := by
    rw [hpdef, hw]; rw [eq_sub_of_add_eq hab]; module
  have hyp : y - p = (-a) • w := by
    rw [hpdef, hw]; rw [eq_sub_of_add_eq' hab]; module
  have D1 := certdro_eq4_descent Z hZ (fun z' => ℓ θ z') (gz θ) Lzz hgrad hlip p x hp hx
  have D2 := certdro_eq4_descent Z hZ (fun z' => ℓ θ z') (gz θ) Lzz hgrad hlip p y hp hy
  rw [hxp, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hb] at D1
  rw [hyp, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ha] at D2
  rw [← hpdef] at hcx
  have A : a * ℓ θ x + b * ℓ θ y - ℓ θ p ≤ Lzz / 2 * (a * b) * ‖w‖ ^ 2 := by
    have e : Lzz / 2 * (a * b) * ‖w‖ ^ 2
        = a * (Lzz / 2 * (b * ‖w‖) ^ 2) + b * (Lzz / 2 * (a * ‖w‖) ^ 2) := by
      rw [eq_sub_of_add_eq hab]; ring
    rw [e]
    have hsplit : ℓ θ p = a * ℓ θ p + b * ℓ θ p := by rw [← add_mul, hab, one_mul]
    nlinarith [hsplit, mul_le_mul_of_nonneg_left D1 ha, mul_le_mul_of_nonneg_left D2 hb]
  have C : γ * (c p z₀ - (a * c x z₀ + b * c y z₀ - a * b * (1 / 2 * ‖w‖ ^ 2))) ≤ 0 := by
    by_cases hN : ‖w‖ = 0
    · have hxy : x = y := by rw [hw, norm_eq_zero, sub_eq_zero] at hN; exact hN
      have hpx : p = x := by rw [hpdef, ← hxy, ← add_smul, hab, one_smul]
      rw [hN, hpx, ← hxy, eq_sub_of_add_eq hab]; ring_nf; simp
    · have hNp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hN)
      have hL0 : 0 ≤ Lzz := by
        have := hlip x hx y hy
        rw [← hw] at this
        have := (norm_nonneg _).trans this
        exact nonneg_of_mul_nonneg_left this hNp
      apply mul_nonpos_of_nonneg_of_nonpos (hL0.trans hγ)
      linarith
  linarith
