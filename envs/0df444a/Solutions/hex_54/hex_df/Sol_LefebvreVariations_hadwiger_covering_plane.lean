-- Prove2me | solution 1 for LefebvreVariations.hadwiger_covering_plane
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T12:28:02.836172+00:00
-- url     : https://prove2.me/submissions/94f4867f-826a-47b1-8423-592ef6389726

import Mathlib

set_option autoImplicit false

section HadwigerPlaneHelpers

open scoped Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def e2 (a b : ℝ) : E2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

private lemma e2_zero (a b : ℝ) : (e2 a b) 0 = a := rfl
private lemma e2_one (a b : ℝ) : (e2 a b) 1 = b := rfl

private lemma e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma inner_E2 (u v : E2) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [RCLike.inner_apply, mul_comm]

private lemma norm_sq_E2 (u : E2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_E2]
  ring

private noncomputable def dir (θ : ℝ) : E2 := e2 (Real.cos θ) (Real.sin θ)

private lemma dir_zero (θ : ℝ) : dir θ 0 = Real.cos θ := rfl
private lemma dir_one (θ : ℝ) : dir θ 1 = Real.sin θ := rfl

private lemma norm_dir (θ : ℝ) : ‖dir θ‖ = 1 := by
  have hsq : ‖dir θ‖ ^ 2 = 1 := by
    rw [norm_sq_E2, dir_zero, dir_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (dir θ)]

private lemma inner_dir (θ φ : ℝ) : inner ℝ (dir θ) (dir φ) = Real.cos (θ - φ) := by
  rw [inner_E2, dir_zero, dir_one, dir_zero, dir_one, Real.cos_sub]

private lemma continuous_dir : Continuous dir := by
  have heq : dir = fun θ => WithLp.toLp 2
      (fun i : Fin 2 => if i = 0 then Real.cos θ else Real.sin θ) := by
    ext θ i
    fin_cases i <;> rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

private lemma dir_add_two_pi (θ : ℝ) : dir (θ + 2 * Real.pi) = dir θ := by
  apply e2_ext <;> simp [dir_zero, dir_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma dir_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    dir (θ + (k : ℝ) * (2 * Real.pi)) = dir θ := by
  apply e2_ext <;> simp [dir_zero, dir_one, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma dir_add_pi (θ : ℝ) : dir (θ + Real.pi) = -dir θ := by
  apply e2_ext
  · simp [dir_zero, Real.cos_add_pi]
  · simp [dir_one, Real.sin_add_pi]

private lemma exists_dir_of_ne_zero (v : E2) (hv : v ≠ 0) :
    ∃ θ : ℝ, ‖v‖ • dir θ = v := by
  let z : ℂ := ⟨v 0, v 1⟩
  have hz_re : z.re = v 0 := rfl
  have hz_im : z.im = v 1 := rfl
  have hz_ne : z ≠ 0 := by
    intro hzero
    apply hv
    apply e2_ext
    · rw [← hz_re, hzero, Complex.zero_re]; rfl
    · rw [← hz_im, hzero, Complex.zero_im]; rfl
  have hnorm : ‖z‖ = ‖v‖ := by
    have h1 : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have h2 : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := norm_sq_E2 v
    have h3 : ‖z‖ ^ 2 = ‖v‖ ^ 2 := by rw [h1, hz_re, hz_im, h2]
    nlinarith [norm_nonneg z, norm_nonneg v]
  refine ⟨z.arg, ?_⟩
  have hv_pos : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  apply e2_ext
  · simp only [PiLp.smul_apply, smul_eq_mul, dir_zero, Complex.cos_arg hz_ne, hz_re, hnorm]
    field_simp
  · simp only [PiLp.smul_apply, smul_eq_mul, dir_one, Complex.sin_arg, hz_im, hnorm]
    field_simp

private lemma dir_lin_comb {θ₁ θ θ₂ : ℝ} (h1 : θ₁ < θ) (h2 : θ < θ₂) (h12 : θ₂ - θ₁ < Real.pi) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s • dir θ₁ + t • dir θ₂ = dir θ := by
  have hsin12 : 0 < Real.sin (θ₂ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) h12
  have hsin2 : 0 < Real.sin (θ₂ - θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsin1 : 0 < Real.sin (θ - θ₁) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  refine ⟨Real.sin (θ₂ - θ) / Real.sin (θ₂ - θ₁), Real.sin (θ - θ₁) / Real.sin (θ₂ - θ₁),
    div_pos hsin2 hsin12, div_pos hsin1 hsin12, ?_⟩
  have hsin_ne : Real.sin (θ₂ - θ₁) ≠ 0 := hsin12.ne'
  apply e2_ext
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dir_zero]
    have hexp : Real.cos θ * Real.sin (θ₂ - θ₁) =
        Real.sin (θ₂ - θ) * Real.cos θ₁ + Real.sin (θ - θ₁) * Real.cos θ₂ := by
      simp only [Real.sin_sub]
      ring
    calc
      Real.sin (θ₂ - θ) / Real.sin (θ₂ - θ₁) * Real.cos θ₁ +
          Real.sin (θ - θ₁) / Real.sin (θ₂ - θ₁) * Real.cos θ₂
          = (Real.sin (θ₂ - θ) * Real.cos θ₁ + Real.sin (θ - θ₁) * Real.cos θ₂) /
              Real.sin (θ₂ - θ₁) := by ring
      _ = (Real.cos θ * Real.sin (θ₂ - θ₁)) / Real.sin (θ₂ - θ₁) := by rw [hexp]
      _ = Real.cos θ := by field_simp
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, dir_one]
    have hexp : Real.sin θ * Real.sin (θ₂ - θ₁) =
        Real.sin (θ₂ - θ) * Real.sin θ₁ + Real.sin (θ - θ₁) * Real.sin θ₂ := by
      simp only [Real.sin_sub]
      ring
    calc
      Real.sin (θ₂ - θ) / Real.sin (θ₂ - θ₁) * Real.sin θ₁ +
          Real.sin (θ - θ₁) / Real.sin (θ₂ - θ₁) * Real.sin θ₂
          = (Real.sin (θ₂ - θ) * Real.sin θ₁ + Real.sin (θ - θ₁) * Real.sin θ₂) /
              Real.sin (θ₂ - θ₁) := by ring
      _ = (Real.sin θ * Real.sin (θ₂ - θ₁)) / Real.sin (θ₂ - θ₁) := by rw [hexp]
      _ = Real.sin θ := by field_simp

private def isOutwardNormal (K : Set E2) (x : E2) (θ : ℝ) : Prop :=
  ∀ y ∈ K, inner ℝ y (dir θ) ≤ inner ℝ x (dir θ)

private lemma isClosed_isOutwardNormal (K : Set E2) (x : E2) :
    IsClosed {θ : ℝ | isOutwardNormal K x θ} := by
  have heq : {θ : ℝ | isOutwardNormal K x θ} =
      ⋂ y ∈ K, {θ : ℝ | inner ℝ y (dir θ) ≤ inner ℝ x (dir θ)} := by
    ext θ; simp [isOutwardNormal]
  rw [heq]
  refine isClosed_biInter fun y _ => ?_
  exact isClosed_le (continuous_const.inner continuous_dir) (continuous_const.inner continuous_dir)

private lemma isOutwardNormal_add_int_mul_two_pi {K : Set E2} {x : E2} {θ : ℝ} (k : ℤ) :
    isOutwardNormal K x (θ + (k : ℝ) * (2 * Real.pi)) ↔ isOutwardNormal K x θ := by
  simp [isOutwardNormal, dir_add_int_mul_two_pi]

private lemma isOutwardNormal_add_two_pi {K : Set E2} {x : E2} {θ : ℝ} :
    isOutwardNormal K x (θ + 2 * Real.pi) ↔ isOutwardNormal K x θ := by
  simp [isOutwardNormal, dir_add_two_pi]

private lemma no_antipodal_normal {K : Set E2} (h0 : (0 : E2) ∈ interior K) {x : E2} {θ : ℝ}
    (h1 : isOutwardNormal K x θ) (h2 : isOutwardNormal K x (θ + Real.pi)) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hmem1 : (ε / 2) • dir θ ∈ K := hball <| by
    rw [mem_ball_zero_iff, norm_smul (ε / 2) (dir θ), norm_dir, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hmem2 : (-(ε / 2)) • dir θ ∈ K := hball <| by
    rw [mem_ball_zero_iff, norm_smul (-(ε / 2)) (dir θ), norm_neg, norm_dir, mul_one,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have hle1 := h1 ((ε / 2) • dir θ) hmem1
  have hle2 := h2 ((-(ε / 2)) • dir θ) hmem2
  rw [dir_add_pi, inner_neg_right, inner_neg_right] at hle2
  rw [real_inner_smul_left, inner_dir, sub_self, Real.cos_zero, mul_one] at hle1
  rw [real_inner_smul_left, inner_dir, sub_self, Real.cos_zero, mul_one] at hle2
  linarith

private lemma outwardNormal_of_pos_comb {K : Set E2} {x : E2} {θ₁ θ₂ θ s t r : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hr : 0 < r)
    (hcomb : s • dir θ₁ + t • dir θ₂ = r • dir θ)
    (h1 : isOutwardNormal K x θ₁) (h2 : isOutwardNormal K x θ₂) :
    isOutwardNormal K x θ := by
  intro y hy
  have hle : inner ℝ y (r • dir θ) ≤ inner ℝ x (r • dir θ) := by
    rw [← hcomb, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right]
    exact add_le_add (mul_le_mul_of_nonneg_left (h1 y hy) hs) (mul_le_mul_of_nonneg_left (h2 y hy) ht)
  rw [inner_smul_right, inner_smul_right] at hle
  exact le_of_mul_le_mul_left hle hr

private lemma outwardNormal_between {K : Set E2} {x : E2} {θ₁ θ θ₂ : ℝ}
    (h1 : θ₁ < θ) (h2 : θ < θ₂) (h12 : θ₂ - θ₁ < Real.pi)
    (hn1 : isOutwardNormal K x θ₁) (hn2 : isOutwardNormal K x θ₂) :
    isOutwardNormal K x θ := by
  obtain ⟨s, t, hs, ht, hcomb⟩ := dir_lin_comb h1 h2 h12
  exact outwardNormal_of_pos_comb hs.le ht.le zero_lt_one (by simpa using hcomb) hn1 hn2

private lemma illuminate_of_neg_inner {K : Set E2} (hconv : Convex ℝ K)
    (h0 : (0 : E2) ∈ interior K) {x : E2} (_hx : x ∈ K) (v : E2)
    (hneg : ∀ θ : ℝ, isOutwardNormal K x θ → inner ℝ (dir θ) v < 0) :
    ∃ t : ℝ, 0 < t ∧ x + t • v ∈ interior K := by
  by_contra hnone
  push Not at hnone
  let R : Set E2 := {y : E2 | ∃ t : ℝ, 0 < t ∧ y = x + t • v}
  have hR_conv : Convex ℝ R := by
    rintro y₁ ⟨t₁, ht1, rfl⟩ y₂ ⟨t₂, ht2, rfl⟩ a b ha hb hab
    refine ⟨a * t₁ + b * t₂, ?_, ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · rw [zero_add] at hab; subst hab; simpa using ht2
      · nlinarith
    · simp only [smul_add, smul_smul]
      rw [← add_assoc, add_right_comm (a • x) _ (b • x), ← add_smul, hab, one_smul, add_assoc,
        ← add_smul]
  have hdisj : Disjoint (interior K) R := by
    rw [Set.disjoint_iff]
    rintro y ⟨hy_int, t, ht, rfl⟩
    exact hnone t ht hy_int
  obtain ⟨f, u, hfu_int, hfu_R⟩ :=
    geometric_hahn_banach_open hconv.interior isOpen_interior hR_conv hdisj
  let n : E2 := e2 (f (e2 1 0)) (f (e2 0 1))
  have hf_eq : ∀ y : E2, f y = inner ℝ y n := fun y => by
    have hy_decomp : y = y 0 • e2 1 0 + y 1 • e2 0 1 := by
      apply e2_ext <;> simp [e2_zero, e2_one]
    conv_lhs => rw [hy_decomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inner_E2, e2_zero, e2_one]
  have hu_pos : 0 < u := by
    have := hfu_int 0 h0
    rwa [map_zero] at this
  have hn_ne : n ≠ 0 := by
    intro hn0
    have hf0 : ∀ y : E2, f y = 0 := fun y => by rw [hf_eq, hn0, inner_zero_right]
    have := hfu_R (x + (1 : ℝ) • v) ⟨1, zero_lt_one, rfl⟩
    rw [hf0] at this
    linarith
  obtain ⟨θ, hθ⟩ := exists_dir_of_ne_zero n hn_ne
  have hn_pos : 0 < ‖n‖ := norm_pos_iff.mpr hn_ne
  have hx_ge : u ≤ f x := by
    by_contra hlt
    push Not at hlt
    have hev : ∀ t : ℝ, 0 < t → u - f x ≤ t * f v := fun t ht => by
      have := hfu_R (x + t • v) ⟨t, ht, rfl⟩
      rw [map_add, map_smul, smul_eq_mul] at this
      linarith
    have hgap : 0 < u - f x := by linarith
    rcases le_or_gt (f v) 0 with hfv | hfv
    · have := hev 1 zero_lt_one; linarith
    · have ht0 : 0 < (u - f x) / (2 * f v) := div_pos hgap (by positivity)
      have := hev ((u - f x) / (2 * f v)) ht0
      have hmul : (u - f x) / (2 * f v) * f v = (u - f x) / 2 := by
        field_simp
      linarith
  have hv_nonneg : 0 ≤ f v := by
    by_contra hlt
    push Not at hlt
    have hfv_neg : 0 < -f v := by linarith
    let t0 : ℝ := max 1 ((f x - u + 1) / (-f v))
    have ht0 : 0 < t0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1 := hfu_R (x + t0 • v) ⟨t0, ht0, rfl⟩
    rw [map_add, map_smul, smul_eq_mul] at h1
    have hle_t : (f x - u + 1) / (-f v) ≤ t0 := le_max_right _ _
    have hmul : t0 * (-f v) ≥ f x - u + 1 := by
      have := mul_le_mul_of_nonneg_right hle_t hfv_neg.le
      rwa [div_mul_cancel₀ _ hfv_neg.ne'] at this
    have h1' : u ≤ f x - t0 * (-f v) := by linear_combination h1
    linarith
  have hnorm : isOutwardNormal K x θ := fun y hy => by
    have hK_cl : K ⊆ closure (interior K) := by
      rw [hconv.closure_interior_eq_closure_of_nonempty_interior ⟨0, h0⟩]
      exact subset_closure
    have hy_cl : y ∈ closure (interior K) := hK_cl hy
    have hfy_le : f y ≤ u := by
      have hmem_cl : f y ∈ closure (f '' interior K) :=
        image_closure_subset_closure_image f.continuous ⟨y, hy_cl, rfl⟩
      have hsub : f '' interior K ⊆ Set.Iic u := by
        rintro _ ⟨a, ha, rfl⟩
        exact (hfu_int a ha).le
      exact isClosed_Iic.closure_subset_iff.mpr hsub hmem_cl
    have hfyx : inner ℝ y n ≤ inner ℝ x n := by
      rw [← hf_eq y, ← hf_eq x]
      exact hfy_le.trans hx_ge
    rw [← hθ, inner_smul_right, inner_smul_right] at hfyx
    exact le_of_mul_le_mul_left hfyx hn_pos
  have hinner_nonneg : 0 ≤ inner ℝ (dir θ) v := by
    have h1 : 0 ≤ inner ℝ v n := by rwa [← hf_eq v]
    rw [← hθ, inner_smul_right, real_inner_comm] at h1
    exact nonneg_of_mul_nonneg_right h1 hn_pos
  exact absurd (hneg θ hnorm) (not_lt_of_ge hinner_nonneg)

private lemma normal_angle_span_lt_pi {K : Set E2} (h0 : (0 : E2) ∈ interior K) {x : E2}
    {θ₁ θ₀ θ₂ : ℝ} (h1 : isOutwardNormal K x θ₁) (h0_n : isOutwardNormal K x θ₀)
    (h2 : isOutwardNormal K x θ₂)
    (h10_pi : θ₀ - θ₁ < Real.pi) (h02_pi : θ₂ - θ₀ < Real.pi) : θ₂ - θ₁ < Real.pi := by
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hge with heq | hgt
  · have h2eq : θ₂ = θ₁ + Real.pi := by linarith
    exact no_antipodal_normal h0 h1 (h2eq ▸ h2)
  · have hmid : isOutwardNormal K x (θ₁ + Real.pi) :=
      outwardNormal_between (by linarith) (by linarith) h02_pi h0_n h2
    exact no_antipodal_normal h0 h1 hmid

private lemma normal_interval_disjoint_interior {K : Set E2} {x y : E2} (hxy : x ≠ y)
    {θ₁ θ θ₂ : ℝ} (h1 : θ₁ < θ) (h2 : θ < θ₂) (h12 : θ₂ - θ₁ < Real.pi)
    (hx1 : isOutwardNormal K x θ₁) (hx2 : isOutwardNormal K x θ₂)
    (hy_mem : y ∈ K) (hx_mem : x ∈ K) :
    ¬ isOutwardNormal K y θ := by
  intro hy
  obtain ⟨s, t, hs, ht, hcomb⟩ := dir_lin_comb h1 h2 h12
  have h1y : inner ℝ y (dir θ₁) ≤ inner ℝ x (dir θ₁) := hx1 y hy_mem
  have h2y : inner ℝ y (dir θ₂) ≤ inner ℝ x (dir θ₂) := hx2 y hy_mem
  have hxy_dir : inner ℝ x (dir θ) ≤ inner ℝ y (dir θ) := hy x hx_mem
  have hsum : s * (inner ℝ x (dir θ₁) - inner ℝ y (dir θ₁)) +
      t * (inner ℝ x (dir θ₂) - inner ℝ y (dir θ₂)) ≤ 0 := by
    have hlin : s * (inner ℝ x (dir θ₁) - inner ℝ y (dir θ₁)) +
        t * (inner ℝ x (dir θ₂) - inner ℝ y (dir θ₂)) =
        inner ℝ x (dir θ) - inner ℝ y (dir θ) := by
      rw [← hcomb, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_right]
      ring
    linarith
  have ht1_nn : 0 ≤ s * (inner ℝ x (dir θ₁) - inner ℝ y (dir θ₁)) :=
    mul_nonneg hs.le (sub_nonneg.mpr h1y)
  have ht2_nn : 0 ≤ t * (inner ℝ x (dir θ₂) - inner ℝ y (dir θ₂)) :=
    mul_nonneg ht.le (sub_nonneg.mpr h2y)
  have hd1 : inner ℝ (x - y) (dir θ₁) = 0 := by
    rw [inner_sub_left]
    have hz1 : s * (inner ℝ x (dir θ₁) - inner ℝ y (dir θ₁)) = 0 := by linarith
    exact (mul_eq_zero.mp hz1).resolve_left hs.ne'
  have hd2 : inner ℝ (x - y) (dir θ₂) = 0 := by
    rw [inner_sub_left]
    have hz2 : t * (inner ℝ x (dir θ₂) - inner ℝ y (dir θ₂)) = 0 := by linarith
    exact (mul_eq_zero.mp hz2).resolve_left ht.ne'
  rw [inner_E2, dir_zero, dir_one] at hd1 hd2
  have hsin_ne : Real.sin (θ₂ - θ₁) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) h12).ne'
  have hz0 : (x - y) 0 = 0 := by
    have hlin : (x - y) 0 * Real.sin (θ₂ - θ₁) =
        ((x - y) 0 * Real.cos θ₁ + (x - y) 1 * Real.sin θ₁) * Real.sin θ₂ -
          ((x - y) 0 * Real.cos θ₂ + (x - y) 1 * Real.sin θ₂) * Real.sin θ₁ := by
      rw [Real.sin_sub]; ring
    rw [hd1, hd2, zero_mul, zero_mul, sub_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_right hsin_ne
  have hz1 : (x - y) 1 = 0 := by
    have hlin : (x - y) 1 * Real.sin (θ₂ - θ₁) =
        ((x - y) 0 * Real.cos θ₂ + (x - y) 1 * Real.sin θ₂) * Real.cos θ₁ -
          ((x - y) 0 * Real.cos θ₁ + (x - y) 1 * Real.sin θ₁) * Real.cos θ₂ := by
      rw [Real.sin_sub]; ring
    rw [hd1, hd2, zero_mul, zero_mul, sub_zero] at hlin
    exact (mul_eq_zero.mp hlin).resolve_right hsin_ne
  exact hxy (sub_eq_zero.mp (e2_ext hz0 hz1))

private lemma neg_inner_dir_of_abs_lt_pi_div_two {θ p : ℝ} (h : |θ - p| < Real.pi / 2) :
    inner ℝ (dir θ) (-dir p) < 0 := by
  rw [inner_neg_right, inner_dir, neg_lt_zero]
  exact Real.cos_pos_of_mem_Ioo (abs_lt.mp h)

private lemma angle_rep_in_Ico (θ β₀ : ℝ) :
    ∃ k : ℤ, θ + (k : ℝ) * (2 * Real.pi) ∈ Set.Ico β₀ (β₀ + 2 * Real.pi) := by
  let q : ℝ := (θ - β₀) / (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  refine ⟨-⌊q⌋, ?_⟩
  have hfl : (⌊q⌋ : ℝ) ≤ q ∧ q < (⌊q⌋ : ℝ) + 1 := ⟨Int.floor_le q, Int.lt_floor_add_one q⟩
  have h1 : (⌊q⌋ : ℝ) * (2 * Real.pi) ≤ θ - β₀ := by
    have h := mul_le_mul_of_nonneg_right hfl.1 h2pi.le
    dsimp [q] at h
    rwa [div_mul_cancel₀ _ h2pi.ne'] at h
  have h2 : θ - β₀ < ((⌊q⌋ : ℝ) + 1) * (2 * Real.pi) := by
    have h := mul_lt_mul_of_pos_right hfl.2 h2pi
    dsimp [q] at h
    rwa [div_mul_cancel₀ _ h2pi.ne'] at h
  constructor
  · push_cast; linarith
  · push_cast; linarith

private lemma quarter_angle_cover {α β : ℝ} (h0 : α ≤ β) (hgap : β - α < Real.pi / 2) :
    ∃ j : Fin 4, ∀ θ ∈ Set.Icc α β,
      inner ℝ (dir θ) (-dir (![(0 : ℝ), Real.pi / 2, Real.pi, 3 * Real.pi / 2] j)) < 0 := by
  have hpi2 : 0 < Real.pi / 2 := by positivity
  let k : ℤ := ⌊α / (Real.pi / 2)⌋
  have hk_le : (k : ℝ) * (Real.pi / 2) ≤ α := by
    have h := mul_le_mul_of_nonneg_right (Int.floor_le (α / (Real.pi / 2))) hpi2.le
    rwa [div_mul_cancel₀ _ hpi2.ne'] at h
  have hk_lt : α < ((k : ℝ) + 1) * (Real.pi / 2) := by
    have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (α / (Real.pi / 2))) hpi2
    rwa [div_mul_cancel₀ _ hpi2.ne'] at h
  let m : ℤ := if α = (k : ℝ) * (Real.pi / 2) then k else k + 1
  have hm_cover : ∀ θ ∈ Set.Icc α β, |θ - (m : ℝ) * (Real.pi / 2)| < Real.pi / 2 := by
    intro θ hθ
    rcases eq_or_lt_of_le hk_le with ha_eq | ha_lt
    · have hm : m = k := if_pos ha_eq.symm
      rw [hm, abs_lt]
      constructor
      · linarith [hθ.1]
      · linarith [hθ.2]
    · have hm : m = k + 1 := if_neg ha_lt.ne'
      rw [hm, abs_lt]
      push_cast
      constructor
      · linarith [hθ.1]
      · linarith [hθ.2]
  let q4 : ℤ := m % 4
  have hq4_nonneg : 0 ≤ q4 := Int.emod_nonneg m (by norm_num)
  have hq4_lt : q4 < 4 := Int.emod_lt_of_pos m (by norm_num)
  let j : Fin 4 := ⟨q4.toNat, by omega⟩
  refine ⟨j, fun θ hθ => ?_⟩
  have hdiv : ∃ r : ℤ, m = q4 + 4 * r := ⟨m / 4, by simp [q4, Int.emod_add_mul_ediv]⟩
  rcases hdiv with ⟨r, hr_eq⟩
  have hmod : ![(0 : ℝ), Real.pi / 2, Real.pi, 3 * Real.pi / 2] j = (q4 : ℝ) * (Real.pi / 2) := by
    have hq_range : q4 = 0 ∨ q4 = 1 ∨ q4 = 2 ∨ q4 = 3 := by omega
    rcases hq_range with hq | hq | hq | hq <;> simp [j, hq] <;> ring
  have hdir_eq : dir (![(0 : ℝ), Real.pi / 2, Real.pi, 3 * Real.pi / 2] j) =
      dir ((m : ℝ) * (Real.pi / 2)) := by
    rw [hmod]
    have hangle : (m : ℝ) * (Real.pi / 2) = (q4 : ℝ) * (Real.pi / 2) + (r : ℝ) * (2 * Real.pi) := by
      rw [hr_eq]; push_cast; ring
    rw [hangle, dir_add_int_mul_two_pi]
  rw [hdir_eq]
  exact neg_inner_dir_of_abs_lt_pi_div_two (hm_cover θ hθ)

private lemma exists_four_dirs_narrow {K : Set E2} (hconv : Convex ℝ K)
    (h0 : (0 : E2) ∈ interior K)
    (hnarrow : ∀ a ∈ K, ∀ θ₁ θ₂ : ℝ,
      isOutwardNormal K a θ₁ → isOutwardNormal K a θ₂ →
      Real.pi / 2 ≤ θ₂ - θ₁ → Real.pi ≤ θ₂ - θ₁) :
    ∃ d : Fin 4 → E2, ∀ x ∈ K, ∃ i : Fin 4, ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K := by
  let p : Fin 4 → ℝ := ![0, Real.pi / 2, Real.pi, 3 * Real.pi / 2]
  let d : Fin 4 → E2 := fun i => -dir (p i)
  refine ⟨d, fun x hxK => ?_⟩
  by_cases hnorm : ∃ θ₀ : ℝ, isOutwardNormal K x θ₀
  · rcases hnorm with ⟨θ₀, hθ₀⟩
    let Sx : Set ℝ := Set.Icc (θ₀ - Real.pi) (θ₀ + Real.pi) ∩ {θ : ℝ | isOutwardNormal K x θ}
    have hSx_closed : IsClosed Sx := isClosed_Icc.inter (isClosed_isOutwardNormal K x)
    have hSx_ne : Sx.Nonempty := ⟨θ₀, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hθ₀⟩
    let α := sInf Sx
    let β := sSup Sx
    have hα_mem : α ∈ Sx := hSx_closed.csInf_mem hSx_ne ⟨θ₀ - Real.pi, fun _ h => h.1.1⟩
    have hβ_mem : β ∈ Sx := hSx_closed.csSup_mem hSx_ne ⟨θ₀ + Real.pi, fun _ h => h.1.2⟩
    have hθ₀_S : θ₀ ∈ Sx := ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hθ₀⟩
    have hα_le_θ₀ : α ≤ θ₀ := csInf_le ⟨θ₀ - Real.pi, fun _ h => h.1.1⟩ hθ₀_S
    have hθ₀_le_β : θ₀ ≤ β := le_csSup ⟨θ₀ + Real.pi, fun _ h => h.1.2⟩ hθ₀_S
    have hα_le : α ≤ β := hα_le_θ₀.trans hθ₀_le_β
    have hθ₀_α_pi : θ₀ - α < Real.pi := by
      have h1 : θ₀ - Real.pi < α := by
        refine lt_of_le_of_ne hα_mem.1.1 ?_
        intro heq
        have h2 : α + 2 * Real.pi = θ₀ + Real.pi := by linarith
        exact no_antipodal_normal h0 hθ₀ (h2 ▸ isOutwardNormal_add_two_pi.mpr hα_mem.2)
      linarith
    have hβ_θ₀_pi : β - θ₀ < Real.pi := by
      have h2 : β < θ₀ + Real.pi := by
        refine lt_of_le_of_ne hβ_mem.1.2 ?_
        intro heq
        exact no_antipodal_normal h0 hθ₀ (heq ▸ hβ_mem.2)
      linarith
    have h_lt_pi : β - α < Real.pi :=
      normal_angle_span_lt_pi h0 hα_mem.2 hθ₀ hβ_mem.2 hθ₀_α_pi hβ_θ₀_pi
    have h_lt_pi2 : β - α < Real.pi / 2 := by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (hnarrow x hxK α β hα_mem.2 hβ_mem.2 hge) h_lt_pi
    obtain ⟨j, hj⟩ := quarter_angle_cover hα_le h_lt_pi2
    refine ⟨j, illuminate_of_neg_inner hconv h0 hxK (d j) fun θ hθ => ?_⟩
    obtain ⟨k, hk⟩ := angle_rep_in_Ico θ (θ₀ - Real.pi)
    let θ' := θ + (k : ℝ) * (2 * Real.pi)
    have hn' : isOutwardNormal K x θ' := (isOutwardNormal_add_int_mul_two_pi k).mpr hθ
    have hθ'S : θ' ∈ Sx := ⟨⟨hk.1, by linarith [hk.2]⟩, hn'⟩
    have hα_le' : α ≤ θ' := csInf_le ⟨θ₀ - Real.pi, fun _ h => h.1.1⟩ hθ'S
    have h_leβ' : θ' ≤ β := le_csSup ⟨θ₀ + Real.pi, fun _ h => h.1.2⟩ hθ'S
    have hdir_eq : dir θ = dir θ' := (dir_add_int_mul_two_pi θ k).symm
    change inner ℝ (dir θ) (-dir (p j)) < 0
    rw [hdir_eq]
    exact hj θ' ⟨hα_le', h_leβ'⟩
  · push Not at hnorm
    exact ⟨0, illuminate_of_neg_inner hconv h0 hxK (d 0) fun θ hθ => absurd hθ (hnorm θ)⟩

private lemma exists_four_dirs_wide {K : Set E2} (hconv : Convex ℝ K)
    (h0 : (0 : E2) ∈ interior K) {a : E2} (haK : a ∈ K) {θ₁ θ₂ : ℝ}
    (ha1 : isOutwardNormal K a θ₁) (ha2 : isOutwardNormal K a θ₂)
    (hgap_lo : Real.pi / 2 ≤ θ₂ - θ₁) (hgap_hi : θ₂ - θ₁ < Real.pi) :
    ∃ d : Fin 4 → E2, ∀ x ∈ K, ∃ i : Fin 4, ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K := by
  let Sa : Set ℝ := Set.Icc (θ₁ - Real.pi) (θ₁ + Real.pi) ∩ {θ : ℝ | isOutwardNormal K a θ}
  have hSa_closed : IsClosed Sa := isClosed_Icc.inter (isClosed_isOutwardNormal K a)
  have hθ₁_S : θ₁ ∈ Sa := ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ha1⟩
  have hSa_ne : Sa.Nonempty := ⟨θ₁, hθ₁_S⟩
  have hθ₂_mem : θ₂ ∈ Sa := ⟨⟨by linarith [Real.pi_pos], by linarith⟩, ha2⟩
  let α₀ : ℝ := sInf Sa
  let β₀ : ℝ := sSup Sa
  have hα₀_mem : α₀ ∈ Sa := hSa_closed.csInf_mem hSa_ne ⟨θ₁ - Real.pi, fun _ h => h.1.1⟩
  have hβ₀_mem : β₀ ∈ Sa := hSa_closed.csSup_mem hSa_ne ⟨θ₁ + Real.pi, fun _ h => h.1.2⟩
  have hα₀_le1 : α₀ ≤ θ₁ := csInf_le ⟨θ₁ - Real.pi, fun _ h => h.1.1⟩ hθ₁_S
  have hθ₂_leβ₀ : θ₂ ≤ β₀ := le_csSup ⟨θ₁ + Real.pi, fun _ h => h.1.2⟩ hθ₂_mem
  have hθ₁_leβ₀ : θ₁ ≤ β₀ := le_trans (by linarith [Real.pi_pos]) hθ₂_leβ₀
  have hθ₁_α₀_pi : θ₁ - α₀ < Real.pi := by
    have h1 : θ₁ - Real.pi < α₀ := by
      refine lt_of_le_of_ne hα₀_mem.1.1 ?_
      intro heq
      have h2 : α₀ + 2 * Real.pi = θ₁ + Real.pi := by linarith
      exact no_antipodal_normal h0 ha1 (h2 ▸ isOutwardNormal_add_two_pi.mpr hα₀_mem.2)
    linarith
  have hβ₀_θ₁_pi : β₀ - θ₁ < Real.pi := by
    have h2 : β₀ < θ₁ + Real.pi := by
      refine lt_of_le_of_ne hβ₀_mem.1.2 ?_
      intro heq
      exact no_antipodal_normal h0 ha1 (heq ▸ hβ₀_mem.2)
    linarith
  have hαβ_lo : Real.pi / 2 ≤ β₀ - α₀ := by linarith
  have hαβ_hi : β₀ - α₀ < Real.pi :=
    normal_angle_span_lt_pi h0 hα₀_mem.2 ha1 hβ₀_mem.2 hθ₁_α₀_pi hβ₀_θ₁_pi
  let p₁ : ℝ := (α₀ + β₀) / 2
  let m : ℝ := p₁ + Real.pi
  let p₂ : ℝ := (β₀ + m) / 2
  let p₃ : ℝ := (m + (α₀ + 2 * Real.pi)) / 2
  have hm_mid : m = (β₀ + (α₀ + 2 * Real.pi)) / 2 := by dsimp [m, p₁]; ring
  have h_not_a_norm : ∀ x ∈ K, x ≠ a → ∀ θ ∈ Set.Ioo α₀ β₀, ¬ isOutwardNormal K x θ :=
    fun x hxK hxa θ hθ =>
      normal_interval_disjoint_interior (Ne.symm hxa) hθ.1 hθ.2 hαβ_hi hα₀_mem.2 hβ₀_mem.2 hxK haK
  have h_rep_a : ∀ θ : ℝ, isOutwardNormal K a θ →
      ∃ θ' ∈ Set.Icc α₀ β₀, dir θ' = dir θ := by
    intro θ hθ
    obtain ⟨k, hk⟩ := angle_rep_in_Ico θ (θ₁ - Real.pi)
    let θ' := θ + (k : ℝ) * (2 * Real.pi)
    have hn' : isOutwardNormal K a θ' := (isOutwardNormal_add_int_mul_two_pi k).mpr hθ
    have hθ'S : θ' ∈ Sa := ⟨⟨hk.1, by linarith [hk.2]⟩, hn'⟩
    exact ⟨θ', ⟨csInf_le ⟨θ₁ - Real.pi, fun _ h => h.1.1⟩ hθ'S,
      le_csSup ⟨θ₁ + Real.pi, fun _ h => h.1.2⟩ hθ'S⟩, dir_add_int_mul_two_pi θ k⟩
  have h_rep_x : ∀ x ∈ K, x ≠ a → ∀ θ : ℝ, isOutwardNormal K x θ →
      ∃ θ' ∈ Set.Icc β₀ (α₀ + 2 * Real.pi), dir θ' = dir θ ∧ isOutwardNormal K x θ' := by
    intro x hxK hxa θ hθ
    obtain ⟨k, hk⟩ := angle_rep_in_Ico θ β₀
    let θ' := θ + (k : ℝ) * (2 * Real.pi)
    have hn' : isOutwardNormal K x θ' := (isOutwardNormal_add_int_mul_two_pi k).mpr hθ
    have hle_end : θ' ≤ α₀ + 2 * Real.pi := by
      by_contra hgt
      push Not at hgt
      have hlt_open : θ' - 2 * Real.pi ∈ Set.Ioo α₀ β₀ := ⟨by linarith, by linarith [hk.2]⟩
      have hsub : (θ' - 2 * Real.pi) + 2 * Real.pi = θ' := sub_add_cancel θ' (2 * Real.pi)
      have hn'' : isOutwardNormal K x (θ' - 2 * Real.pi) :=
        isOutwardNormal_add_two_pi.mp (hsub.symm ▸ hn')
      exact h_not_a_norm x hxK hxa (θ' - 2 * Real.pi) hlt_open hn''
    exact ⟨θ', ⟨hk.1, hle_end⟩, dir_add_int_mul_two_pi θ k, hn'⟩
  have hp₁_mem : p₁ ∈ Set.Ioo α₀ β₀ :=
    ⟨by dsimp [p₁]; linarith [Real.pi_pos], by dsimp [p₁]; linarith [Real.pi_pos]⟩
  have h_dichotomy : ∀ x ∈ K, x ≠ a →
      ∀ φ₁ φ₂ : ℝ, β₀ ≤ φ₁ → φ₁ < m → m < φ₂ → φ₂ ≤ α₀ + 2 * Real.pi →
        isOutwardNormal K x φ₁ → isOutwardNormal K x φ₂ →
        isOutwardNormal K x m ∧ φ₂ - φ₁ < Real.pi := by
    intro x hxK hxa φ₁ φ₂ hφ1_lo hφ1_lt hlt_φ2 hφ2_hi hn1 hn2
    have hspan : φ₂ - φ₁ < Real.pi := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have h2eq : φ₂ = φ₁ + Real.pi := by linarith
        exact no_antipodal_normal h0 hn1 (h2eq ▸ hn2)
      · have hsmall : (φ₁ + 2 * Real.pi) - φ₂ < Real.pi := by linarith
        have hn1' : isOutwardNormal K x (φ₁ + 2 * Real.pi) := isOutwardNormal_add_two_pi.mpr hn1
        have hlo : φ₂ < p₁ + 2 * Real.pi := by linarith [hp₁_mem.1]
        have hhi : p₁ + 2 * Real.pi < φ₁ + 2 * Real.pi := by linarith [hp₁_mem.2]
        have hnp : isOutwardNormal K x (p₁ + 2 * Real.pi) :=
          outwardNormal_between hlo hhi hsmall hn2 hn1'
        exact h_not_a_norm x hxK hxa p₁ hp₁_mem (isOutwardNormal_add_two_pi.mp hnp)
    exact ⟨outwardNormal_between hφ1_lt hlt_φ2 hspan hn1 hn2, hspan⟩
  by_cases hmid : ∃ b ∈ K, b ≠ a ∧ ∃ φ₁ φ₂ : ℝ,
      β₀ ≤ φ₁ ∧ φ₁ < m ∧ m < φ₂ ∧ φ₂ ≤ α₀ + 2 * Real.pi ∧
      isOutwardNormal K b φ₁ ∧ isOutwardNormal K b φ₂
  · rcases hmid with ⟨b, hbK, hba, φ₁, φ₂, hφ1_lo, hφ1_lt, hlt_φ2, hφ2_hi, hb1, hb2⟩
    have hbm_and_gap := h_dichotomy b hbK hba φ₁ φ₂ hφ1_lo hφ1_lt hlt_φ2 hφ2_hi hb1 hb2
    let Sb : Set ℝ := Set.Icc β₀ (α₀ + 2 * Real.pi) ∩ {θ : ℝ | isOutwardNormal K b θ}
    have hSb_closed : IsClosed Sb := isClosed_Icc.inter (isClosed_isOutwardNormal K b)
    have hSb_ne : Sb.Nonempty := ⟨m, ⟨by linarith [hm_mid], by linarith [hm_mid]⟩, hbm_and_gap.1⟩
    let α_b : ℝ := sInf Sb
    let β_b : ℝ := sSup Sb
    have hαb_mem : α_b ∈ Sb := hSb_closed.csInf_mem hSb_ne ⟨β₀, fun _ h => h.1.1⟩
    have hβb_mem : β_b ∈ Sb := hSb_closed.csSup_mem hSb_ne ⟨α₀ + 2 * Real.pi, fun _ h => h.1.2⟩
    have hαb_lt_m : α_b < m := lt_of_le_of_lt
      (csInf_le ⟨β₀, fun _ h => h.1.1⟩ ⟨⟨hφ1_lo, by linarith⟩, hb1⟩) hφ1_lt
    have hm_lt_βb : m < β_b := lt_of_lt_of_le hlt_φ2
      (le_csSup ⟨α₀ + 2 * Real.pi, fun _ h => h.1.2⟩ ⟨⟨by linarith, hφ2_hi⟩, hb2⟩)
    have hbm_span : β_b - α_b < Real.pi :=
      (h_dichotomy b hbK hba α_b β_b hαb_mem.1.1 hαb_lt_m hm_lt_βb hβb_mem.1.2
        hαb_mem.2 hβb_mem.2).2
    let p₄ : ℝ := (α_b + β_b) / 2
    let d : Fin 4 → E2 := ![-dir p₁, -dir p₂, -dir p₃, -dir p₄]
    refine ⟨d, fun x hxK => ?_⟩
    by_cases hxa : x = a
    · subst hxa
      refine ⟨0, illuminate_of_neg_inner hconv h0 haK (d 0) fun θ hθ => ?_⟩
      obtain ⟨θ', hθ'mem, hdir_eq⟩ := h_rep_a θ hθ
      change inner ℝ (dir θ) (-dir p₁) < 0
      rw [← hdir_eq]
      exact neg_inner_dir_of_abs_lt_pi_div_two
        (abs_lt.mpr ⟨by dsimp [p₁]; linarith [hθ'mem.1], by dsimp [p₁]; linarith [hθ'mem.2]⟩)
    · by_cases hxb : x = b
      · subst hxb
        refine ⟨3, illuminate_of_neg_inner hconv h0 hbK (d 3) fun θ hθ => ?_⟩
        obtain ⟨θ', hθ'mem, hdir_eq, hθ'n⟩ := h_rep_x x hbK hba θ hθ
        have hθ'S : θ' ∈ Sb := ⟨hθ'mem, hθ'n⟩
        have hα_le : α_b ≤ θ' := csInf_le ⟨β₀, fun _ h => h.1.1⟩ hθ'S
        have h_leβ : θ' ≤ β_b := le_csSup ⟨α₀ + 2 * Real.pi, fun _ h => h.1.2⟩ hθ'S
        change inner ℝ (dir θ) (-dir p₄) < 0
        rw [← hdir_eq]
        exact neg_inner_dir_of_abs_lt_pi_div_two
          (abs_lt.mpr ⟨by dsimp [p₄]; linarith, by dsimp [p₄]; linarith⟩)
      · have hx_no_m : ¬ isOutwardNormal K x m :=
          normal_interval_disjoint_interior (Ne.symm hxb) hαb_lt_m hm_lt_βb hbm_span
            hαb_mem.2 hβb_mem.2 hxK hbK
        by_cases h_exists_lo : ∃ φ : ℝ, φ ∈ Set.Icc β₀ m ∧ isOutwardNormal K x φ
        · have hall_lo : ∀ θ' ∈ Set.Icc β₀ (α₀ + 2 * Real.pi), isOutwardNormal K x θ' → θ' ≤ m := by
            intro θ' hθ'mem hn'
            by_contra hgt
            push Not at hgt
            rcases h_exists_lo with ⟨φ, hφmem, hφn⟩
            rcases eq_or_lt_of_le hφmem.2 with rfl | hφlt
            · exact hx_no_m hφn
            · exact hx_no_m (h_dichotomy x hxK hxa φ θ' hφmem.1 hφlt hgt hθ'mem.2 hφn hn').1
          refine ⟨1, illuminate_of_neg_inner hconv h0 hxK (d 1) fun θ hθ => ?_⟩
          obtain ⟨θ', hθ'mem, hdir_eq, hθ'n⟩ := h_rep_x x hxK hxa θ hθ
          have hθ'le : θ' ≤ m := hall_lo θ' hθ'mem hθ'n
          change inner ℝ (dir θ) (-dir p₂) < 0
          rw [← hdir_eq]
          exact neg_inner_dir_of_abs_lt_pi_div_two
            (abs_lt.mpr ⟨by dsimp [p₂]; linarith [hm_mid, hθ'mem.1],
              by dsimp [p₂]; linarith [hm_mid]⟩)
        · push Not at h_exists_lo
          refine ⟨2, illuminate_of_neg_inner hconv h0 hxK (d 2) fun θ hθ => ?_⟩
          obtain ⟨θ', hθ'mem, hdir_eq, hθ'n⟩ := h_rep_x x hxK hxa θ hθ
          have hθ'ge : m ≤ θ' := by
            by_contra hlt
            push Not at hlt
            exact h_exists_lo θ' ⟨hθ'mem.1, hlt.le⟩ hθ'n
          change inner ℝ (dir θ) (-dir p₃) < 0
          rw [← hdir_eq]
          exact neg_inner_dir_of_abs_lt_pi_div_two
            (abs_lt.mpr ⟨by dsimp [p₃]; linarith [hm_mid],
              by dsimp [p₃]; linarith [hm_mid, hθ'mem.2]⟩)
  · push Not at hmid
    let d : Fin 4 → E2 := ![-dir p₁, -dir p₂, -dir p₃, -dir p₁]
    refine ⟨d, fun x hxK => ?_⟩
    by_cases hxa : x = a
    · subst hxa
      refine ⟨0, illuminate_of_neg_inner hconv h0 haK (d 0) fun θ hθ => ?_⟩
      obtain ⟨θ', hθ'mem, hdir_eq⟩ := h_rep_a θ hθ
      change inner ℝ (dir θ) (-dir p₁) < 0
      rw [← hdir_eq]
      exact neg_inner_dir_of_abs_lt_pi_div_two
        (abs_lt.mpr ⟨by dsimp [p₁]; linarith [hθ'mem.1], by dsimp [p₁]; linarith [hθ'mem.2]⟩)
    · by_cases h_exists_gt : ∃ φ : ℝ, φ ∈ Set.Ioc m (α₀ + 2 * Real.pi) ∧ isOutwardNormal K x φ
      · rcases h_exists_gt with ⟨φ₂, hφ2mem, hφ2n⟩
        refine ⟨2, illuminate_of_neg_inner hconv h0 hxK (d 2) fun θ hθ => ?_⟩
        obtain ⟨θ', hθ'mem, hdir_eq, hθ'n⟩ := h_rep_x x hxK hxa θ hθ
        have hθ'ge : m ≤ θ' := by
          by_contra hlt
          push Not at hlt
          exact hmid x hxK hxa θ' φ₂ hθ'mem.1 hlt hφ2mem.1 hφ2mem.2 hθ'n hφ2n
        change inner ℝ (dir θ) (-dir p₃) < 0
        rw [← hdir_eq]
        exact neg_inner_dir_of_abs_lt_pi_div_two
          (abs_lt.mpr ⟨by dsimp [p₃]; linarith [hm_mid],
            by dsimp [p₃]; linarith [hm_mid, hθ'mem.2]⟩)
      · push Not at h_exists_gt
        refine ⟨1, illuminate_of_neg_inner hconv h0 hxK (d 1) fun θ hθ => ?_⟩
        obtain ⟨θ', hθ'mem, hdir_eq, hθ'n⟩ := h_rep_x x hxK hxa θ hθ
        have hθ'le : θ' ≤ m := by
          by_contra hgt
          push Not at hgt
          exact h_exists_gt θ' ⟨hgt, hθ'mem.2⟩ hθ'n
        change inner ℝ (dir θ) (-dir p₂) < 0
        rw [← hdir_eq]
        exact neg_inner_dir_of_abs_lt_pi_div_two
          (abs_lt.mpr ⟨by dsimp [p₂]; linarith [hm_mid, hθ'mem.1],
            by dsimp [p₂]; linarith [hm_mid]⟩)

private lemma exists_four_illuminating_dirs {K : Set E2} (hconv : Convex ℝ K)
    (h0 : (0 : E2) ∈ interior K) :
    ∃ d : Fin 4 → E2, ∀ x ∈ K, ∃ i : Fin 4, ∃ t : ℝ, 0 < t ∧ x + t • d i ∈ interior K := by
  by_cases hwide : ∃ a ∈ K, ∃ θ₁ θ₂ : ℝ,
      isOutwardNormal K a θ₁ ∧ isOutwardNormal K a θ₂ ∧
      Real.pi / 2 ≤ θ₂ - θ₁ ∧ θ₂ - θ₁ < Real.pi
  · rcases hwide with ⟨a, haK, θ₁, θ₂, ha1, ha2, hgap_lo, hgap_hi⟩
    exact exists_four_dirs_wide hconv h0 haK ha1 ha2 hgap_lo hgap_hi
  · push Not at hwide
    exact exists_four_dirs_narrow hconv h0 hwide

private lemma covering_of_zero_mem_interior {K : Set E2} (hK : IsCompact K)
    (hconv : Convex ℝ K) (h0 : (0 : E2) ∈ interior K) :
    ∃ (c : Fin 4 → E2) (r : Fin 4 → ℝ),
      (∀ i, 0 < r i ∧ r i < 1) ∧
      K ⊆ ⋃ i, (fun x => c i + r i • x) '' K := by
  obtain ⟨d, hd⟩ := exists_four_illuminating_dirs hconv h0
  let U : Fin 4 × ℕ → Set E2 := fun p => {x : E2 | x + ((p.2 : ℝ) + 1)⁻¹ • d p.1 ∈ interior K}
  have hU_open : ∀ p : Fin 4 × ℕ, IsOpen (U p) := fun p =>
    isOpen_interior.preimage (continuous_id.add continuous_const)
  have hU_cov : K ⊆ ⋃ p : Fin 4 × ℕ, U p := by
    intro x hx
    obtain ⟨i, t, ht, hxt⟩ := hd x hx
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt ht
    have hinv_pos : 0 < ((N : ℝ) + 1)⁻¹ := by positivity
    have hinv_lt : ((N : ℝ) + 1)⁻¹ < t := by simpa [one_div] using hN
    have hmem : x + (((N : ℝ) + 1)⁻¹ / t) • (t • d i) ∈ interior K :=
      hconv.add_smul_mem_interior hx hxt ⟨div_pos hinv_pos ht, (div_le_one ht).mpr hinv_lt.le⟩
    rw [smul_smul, div_mul_cancel₀ _ ht.ne'] at hmem
    exact Set.mem_iUnion.mpr ⟨(i, N), hmem⟩
  obtain ⟨T₁, hT₁⟩ := hK.elim_finite_subcover U hU_open hU_cov
  let N₁ : ℕ := T₁.sup Prod.snd
  let s : ℝ := ((N₁ : ℝ) + 1)⁻¹
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_mem : ∀ x ∈ K, ∃ i : Fin 4, x + s • d i ∈ interior K := by
    intro x hx
    obtain ⟨⟨i, n⟩, hpT, hxp⟩ := Set.mem_iUnion₂.mp (hT₁ hx)
    have hn_le : n ≤ N₁ := Finset.le_sup (f := Prod.snd) hpT
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hinv_le : s ≤ ((n : ℝ) + 1)⁻¹ := by
      dsimp [s]
      exact inv_anti₀ hn_pos (by exact_mod_cast Nat.succ_le_succ hn_le)
    let τ : ℝ := s / ((n : ℝ) + 1)⁻¹
    have hτ0 : 0 < τ := div_pos hs_pos (by positivity)
    have hτ1 : τ ≤ 1 := (div_le_one (by positivity)).mpr hinv_le
    have hmem := hconv.add_smul_mem_interior hx hxp ⟨hτ0, hτ1⟩
    rw [smul_smul, div_mul_cancel₀ _ (inv_ne_zero hn_pos.ne')] at hmem
    exact ⟨i, hmem⟩
  let W : Fin 4 × ℕ → Set E2 := fun p =>
    {x : E2 | (1 - ((p.2 : ℝ) + 2)⁻¹)⁻¹ • (x + s • d p.1) ∈ interior K}
  have hW_open : ∀ p : Fin 4 × ℕ, IsOpen (W p) := fun p =>
    isOpen_interior.preimage ((continuous_id.add (continuous_const (y := s • d p.1))).const_smul
      ((1 - ((p.2 : ℝ) + 2)⁻¹)⁻¹))
  have hW_cov : K ⊆ ⋃ p : Fin 4 × ℕ, W p := by
    intro x hx
    obtain ⟨i, hy⟩ := hs_mem x hx
    let y := x + s • d i
    have hcont : ContinuousAt (fun t : ℝ => (1 - t)⁻¹ • y) 0 := by
      have h1 : ContinuousAt (fun t : ℝ => (1 - t)⁻¹) 0 :=
        ContinuousAt.inv₀ (continuousAt_const.sub continuousAt_id) (by norm_num)
      exact h1.smul continuousAt_const
    have hnhds : {t : ℝ | (1 - t)⁻¹ • y ∈ interior K} ∈ 𝓝 (0 : ℝ) :=
      hcont.tendsto (isOpen_interior.mem_nhds (by simpa [y] using hy))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    have hk_in : ((k : ℝ) + 2)⁻¹ ∈ Metric.ball (0 : ℝ) δ := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]
      have hle : ((k : ℝ) + 2)⁻¹ ≤ ((k : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by linarith)
      exact lt_of_le_of_lt hle (by simpa [one_div] using hk)
    exact Set.mem_iUnion.mpr ⟨(i, k), hball hk_in⟩
  obtain ⟨T₂, hT₂⟩ := hK.elim_finite_subcover W hW_open hW_cov
  let N₂ : ℕ := T₂.sup Prod.snd
  let r : ℝ := 1 - ((N₂ : ℝ) + 2)⁻¹
  have hN₂_pos : (0 : ℝ) < (N₂ : ℝ) + 2 := by positivity
  have hr_gt : 0 < r := by
    dsimp [r]
    have : ((N₂ : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hr_lt : r < 1 := by
    dsimp [r]
    have : (0 : ℝ) < ((N₂ : ℝ) + 2)⁻¹ := by positivity
    linarith
  refine ⟨fun i => -(s • d i), fun _ => r, fun _ => ⟨hr_gt, hr_lt⟩, ?_⟩
  intro x hx
  obtain ⟨⟨i, k⟩, hkT, hxk⟩ := Set.mem_iUnion₂.mp (hT₂ hx)
  have hk_le : k ≤ N₂ := Finset.le_sup (f := Prod.snd) hkT
  let rk : ℝ := 1 - ((k : ℝ) + 2)⁻¹
  have hrk_pos : 0 < rk := by
    dsimp [rk]
    have : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hrk_le : rk ≤ r := by
    dsimp [rk, r]
    have hinv : ((N₂ : ℝ) + 2)⁻¹ ≤ ((k : ℝ) + 2)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk_le 2)
    linarith
  let y := x + s • d i
  have hy_mem : rk⁻¹ • y ∈ interior K := hxk
  have hcomb : r⁻¹ • y = (rk / r) • (rk⁻¹ • y) + (1 - rk / r) • (0 : E2) := by
    rw [smul_zero, add_zero, smul_smul]
    congr 1
    field_simp [hrk_pos.ne', hr_gt.ne']
  have hscaled : r⁻¹ • y ∈ interior K := by
    rw [hcomb]
    exact hconv.interior hy_mem h0 (div_pos hrk_pos hr_gt).le
      (sub_nonneg.mpr ((div_le_one hr_gt).mpr hrk_le)) (by ring)
  refine Set.mem_iUnion.mpr ⟨i, r⁻¹ • y, interior_subset hscaled, ?_⟩
  dsimp [y]
  rw [smul_smul, mul_inv_cancel₀ hr_gt.ne', one_smul]
  abel

end HadwigerPlaneHelpers

theorem solution (K : Set (EuclideanSpace ℝ (Fin 2)))
    (hK : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty) :
    ∃ (c : Fin 4 → EuclideanSpace ℝ (Fin 2)) (r : Fin 4 → ℝ),
      (∀ i, 0 < r i ∧ r i < 1) ∧
      K ⊆ ⋃ i, (fun x => c i + r i • x) '' K := by
  obtain ⟨p₀, hp₀⟩ := hint
  let T : E2 ≃ₜ E2 := Homeomorph.addLeft (-p₀)
  let K' : Set E2 := T '' K
  have hK' : IsCompact K' := hK.image T.continuous
  have hconv' : Convex ℝ K' := hconv.translate (-p₀)
  have h0' : (0 : E2) ∈ interior K' := by
    have heq : interior K' = T '' interior K := by
      simpa [K'] using T.image_interior K |>.symm
    rw [heq]
    refine ⟨p₀, hp₀, ?_⟩
    simp [T]
  obtain ⟨c', r, hr, hcov'⟩ := covering_of_zero_mem_interior hK' hconv' h0'
  refine ⟨fun i => c' i + (1 - r i) • p₀, r, hr, ?_⟩
  intro x hx
  have hx' : x - p₀ ∈ K' := ⟨x, hx, by simp [T, sub_eq_neg_add]⟩
  obtain ⟨i, y', hy', heq⟩ := Set.mem_iUnion.mp (hcov' hx')
  rcases hy' with ⟨y, hy, rfl⟩
  refine Set.mem_iUnion.mpr ⟨i, y, hy, ?_⟩
  have hTeq : T y = y - p₀ := by simp [T, sub_eq_neg_add]
  dsimp only at heq ⊢
  rw [hTeq] at heq
  calc
    c' i + (1 - r i) • p₀ + r i • y = c' i + r i • (y - p₀) + p₀ := by
        simp only [smul_sub, sub_smul, one_smul]
        abel
    _ = (x - p₀) + p₀ := by rw [heq]
    _ = x := sub_add_cancel x p₀
