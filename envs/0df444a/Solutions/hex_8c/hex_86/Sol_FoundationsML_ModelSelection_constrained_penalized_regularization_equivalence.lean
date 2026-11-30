-- Prove2me | solution 1 for FoundationsML.ModelSelection.constrained_penalized_regularization_equivalence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:11:27.873952+00:00
-- url     : https://prove2.me/submissions/5854e2c7-c584-4269-8828-65e4546ce230

import Mathlib

open Set

theorem solution :
    (∀ {α : Type} (D : Set α) (F R : α → ℝ) (lam : ℝ), 0 ≤ lam → ∀ h ∈ D,
      (∀ g ∈ D, F h + lam * R h ≤ F g + lam * R g) →
      ∀ g ∈ D, R g ≤ R h → F h ≤ F g) ∧
    (∀ {E : Type} [AddCommGroup E] [Module ℝ E] (D : Set E) (F R : E → ℝ) (γ : ℝ),
      ConvexOn ℝ D F → ConvexOn ℝ D R → (∃ h₀ ∈ D, R h₀ < γ) →
      ∀ hs ∈ D, R hs ≤ γ → (∀ h ∈ D, R h ≤ γ → F hs ≤ F h) →
      ∃ lam : ℝ, 0 ≤ lam ∧ lam * (R hs - γ) = 0 ∧
        ∀ h ∈ D, F hs + lam * R hs ≤ F h + lam * R h) := by
  refine ⟨?_, ?_⟩
  · intro α D F R lam hlam h _ hmin g hg hR
    have := hmin g hg
    have : lam * R g ≤ lam * R h := mul_le_mul_of_nonneg_left hR hlam
    linarith
  · intro E _ _ D F R γ hF hR hslater hs hsD hsγ hsmin
    obtain ⟨h₀, h₀D, h₀γ⟩ := hslater
    set p := F hs with hp
    let A : Set (ℝ × ℝ) := {x | ∃ h ∈ D, R h - γ ≤ x.1 ∧ F h ≤ x.2}
    let B : Set (ℝ × ℝ) := Iio 0 ×ˢ Iio p
    have hAconv : Convex ℝ A := by
      intro x hx y hy a b ha hb hab
      obtain ⟨h1, h1D, h1R, h1F⟩ := hx
      obtain ⟨h2, h2D, h2R, h2F⟩ := hy
      refine ⟨a • h1 + b • h2, hF.1 h1D h2D ha hb hab, ?_, ?_⟩
      · have := hR.2 h1D h2D ha hb hab
        simp only [smul_eq_mul] at this
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        have e1 := mul_le_mul_of_nonneg_left h1R ha
        have e2 := mul_le_mul_of_nonneg_left h2R hb
        have : a * γ + b * γ = γ := by rw [← add_mul, hab, one_mul]
        nlinarith
      · have := hF.2 h1D h2D ha hb hab
        simp only [smul_eq_mul] at this
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        have e1 := mul_le_mul_of_nonneg_left h1F ha
        have e2 := mul_le_mul_of_nonneg_left h2F hb
        linarith
    have hBopen : IsOpen B := isOpen_Iio.prod isOpen_Iio
    have hBconv : Convex ℝ B := (convex_Iio 0).prod (convex_Iio p)
    have hdisj : Disjoint B A := by
      rw [Set.disjoint_left]
      rintro x ⟨hx1, hx2⟩ ⟨h, hD, h1, h2⟩
      simp only [mem_Iio] at hx1 hx2
      have := hsmin h hD (by linarith)
      linarith
    obtain ⟨f, c, hfB, hfA⟩ := geometric_hahn_banach_open hBconv hBopen hAconv hdisj
    set a := f (1, 0) with ha
    set b := f (0, 1) with hb
    have hf : ∀ x : ℝ × ℝ, f x = a * x.1 + b * x.2 := by
      intro x
      have : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [this]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ha, hb]; ring
    have hmemB : ∀ u w : ℝ, u < 0 → w < p → a * u + b * w < c := by
      intro u w hu hw
      have := hfB (u, w) ⟨hu, hw⟩
      rwa [hf] at this
    have hmemA : ∀ h ∈ D, c ≤ a * (R h - γ) + b * F h := by
      intro h hD
      have := hfA (R h - γ, F h) ⟨h, hD, le_rfl, le_rfl⟩
      rwa [hf] at this
    -- a ≥ 0
    have ha0 : 0 ≤ a := by
      by_contra hneg
      push Not at hneg
      set t := (|c - b * (p - 1)| + 1) / (-a)
      have ht : 0 < t := div_pos (by positivity) (by linarith)
      have hat : -a * t = |c - b * (p - 1)| + 1 := by
        simp only [t]; field_simp [hneg.ne]
      have := hmemB (-t) (p - 1) (by linarith) (by linarith)
      have := le_abs_self (c - b * (p - 1))
      nlinarith
    have hb0 : 0 ≤ b := by
      by_contra hneg
      push Not at hneg
      set t := (|c + a - b * p| + 1) / (-b)
      have ht : 0 < t := div_pos (by positivity) (by linarith)
      have hbt : -b * t = |c + a - b * p| + 1 := by
        simp only [t]; field_simp [hneg.ne]
      have := hmemB (-1) (p - t) (by norm_num) (by linarith)
      have := le_abs_self (c + a - b * p)
      nlinarith
    have hbp : b * p ≤ c := by
      by_contra hneg
      push Not at hneg
      set ε := (b * p - c) / (a + b + 1)
      have hε : 0 < ε := div_pos (by linarith) (by linarith)
      have hεe : (a + b + 1) * ε = b * p - c := by
        simp only [ε]; field_simp
      have := hmemB (-ε) (p - ε) (by linarith) (by linarith)
      nlinarith
    have hbpos : 0 < b := by
      rcases hb0.lt_or_eq with hpos | hzero
      · exact hpos
      · exfalso
        rw [← hzero] at hbp hmemA hmemB
        have h1 := hmemA h₀ h₀D
        have ha00 : a = 0 := by
          by_contra hne
          have hapos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm hne)
          have : a * (R h₀ - γ) < 0 := mul_neg_of_pos_of_neg hapos (by linarith)
          linarith
        rw [ha00] at hmemA hmemB
        have := hmemB (-1) (p - 1) (by norm_num) (by linarith)
        have := hmemA hs hsD
        linarith
    refine ⟨a / b, div_nonneg ha0 hb0, ?_, ?_⟩
    · have key := hmemA hs hsD
      have h1 : 0 ≤ a / b * (R hs - γ) := by
        have : b * p ≤ a * (R hs - γ) + b * p := by rw [← hp] at key; linarith
        have : 0 ≤ a * (R hs - γ) := by linarith
        rw [div_mul_eq_mul_div]
        exact div_nonneg this hb0
      have h2 : a / b * (R hs - γ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (div_nonneg ha0 hb0) (by linarith)
      linarith
    · intro h hD
      have key := hmemA h hD
      have keys := hmemA hs hsD
      have hcs : 0 ≤ a * (R hs - γ) := by rw [← hp] at keys; linarith
      have hcs' : a * (R hs - γ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos ha0 (by linarith)
      have e : b * (F hs + a / b * R hs) = b * p + a * R hs := by
        rw [hp]; field_simp
      have e2 : b * (F h + a / b * R h) = b * F h + a * R h := by
        field_simp
      have : b * (F hs + a / b * R hs) ≤ b * (F h + a / b * R h) := by
        rw [e, e2]; nlinarith
      exact le_of_mul_le_mul_left this hbpos
