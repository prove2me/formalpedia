-- Prove2me | solution 1 for GaussianSweep.lemma_8_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T15:50:15.837277+00:00
-- url     : https://prove2.me/submissions/4177a62d-31f1-45ad-bf15-40c1af4a4afd

import Mathlib

open Real Matrix

namespace GS810

lemma quad_nonneg (a b c x y z : ℝ) (hb : b ^ 2 ≤ 1) (hc : c ^ 2 ≤ 1)
    (hd : 0 ≤ 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) :
    0 ≤ x * (x + c * y + b * z) + y * (c * x + y + a * z) + z * (b * x + a * y + z) := by
  have key : (1 - c ^ 2) * (x * (x + c * y + b * z) + y * (c * x + y + a * z)
      + z * (b * x + a * y + z)) = (1 - c ^ 2) * (x + c * y + b * z) ^ 2
      + ((1 - c ^ 2) * y + (a - b * c) * z) ^ 2
      + (1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) * z ^ 2 := by ring
  rcases lt_or_eq_of_le hc with h | h
  · have h1 : 0 < 1 - c ^ 2 := by linarith
    refine (mul_nonneg_iff_of_pos_left h1).mp ?_
    rw [key]; positivity
  · have hab : a - b * c = 0 := by nlinarith [sq_nonneg (a - b * c)]
    have : x * (x + c * y + b * z) + y * (c * x + y + a * z) + z * (b * x + a * y + z)
        = (x + c * y + b * z) ^ 2 + (1 - c ^ 2) * y ^ 2 + 2 * (a - b * c) * y * z
          + (1 - b ^ 2) * z ^ 2 := by ring
    rw [this, hab, h]; nlinarith [sq_nonneg (x + c * y + b * z), sq_nonneg z]

lemma quad_pos (a b c x y z : ℝ) (hc : c ^ 2 ≤ 1)
    (hd : 0 < 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) (hne : ¬ (x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < x * (x + c * y + b * z) + y * (c * x + y + a * z) + z * (b * x + a * y + z) := by
  have key : (1 - c ^ 2) * (x * (x + c * y + b * z) + y * (c * x + y + a * z)
      + z * (b * x + a * y + z)) = (1 - c ^ 2) * (x + c * y + b * z) ^ 2
      + ((1 - c ^ 2) * y + (a - b * c) * z) ^ 2
      + (1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2) * z ^ 2 := by ring
  have h1 : 0 < 1 - c ^ 2 := by
    rcases lt_or_eq_of_le hc with h | h
    · linarith
    · exfalso
      have : 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 = -(a - b * c) ^ 2 := by
        have : c ^ 2 = 1 := h
        linear_combination (b ^ 2 - 1) * this
      nlinarith [sq_nonneg (a - b * c)]
  refine (mul_pos_iff_of_pos_left h1).mp ?_
  rw [key]
  by_contra hle
  push Not at hle
  have s1 := mul_nonneg h1.le (sq_nonneg (x + c * y + b * z))
  have s2 := sq_nonneg ((1 - c ^ 2) * y + (a - b * c) * z)
  have s3 := mul_nonneg hd.le (sq_nonneg z)
  have hz : z ^ 2 = 0 := by
    by_contra hz
    have : 0 < z ^ 2 := lt_of_le_of_ne (sq_nonneg z) (Ne.symm hz)
    nlinarith [mul_pos hd this]
  have hz' : z = 0 := by simpa using hz
  subst hz'
  have hy2 : ((1 - c ^ 2) * y) ^ 2 = 0 := by nlinarith
  have hy : y = 0 := by
    have : (1 - c ^ 2) * y = 0 := by simpa using hy2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  subst hy
  have hx2 : (1 - c ^ 2) * x ^ 2 = 0 := by nlinarith
  have hx : x = 0 := by
    rcases mul_eq_zero.mp hx2 with h | h
    · linarith
    · simpa using h
  exact hne ⟨hx, rfl, rfl⟩

lemma f1_le (α β γ : ℝ) (hα : α ∈ Set.Icc 0 π) (hβ : β ∈ Set.Icc 0 π) (hγ : γ ∈ Set.Icc 0 π) :
    cos (β + γ) ≤ cos α ↔ α ≤ β + γ ∧ α + β + γ ≤ 2 * π := by
  obtain ⟨hα0, hαπ⟩ := hα; obtain ⟨hβ0, hβπ⟩ := hβ; obtain ⟨hγ0, hγπ⟩ := hγ
  rcases le_or_gt (β + γ) π with h | h
  · rw [strictAntiOn_cos.le_iff_ge ⟨by linarith, h⟩ ⟨hα0, hαπ⟩]
    constructor
    · intro h'; exact ⟨h', by linarith⟩
    · exact fun h' => h'.1
  · rw [← cos_two_pi_sub, strictAntiOn_cos.le_iff_ge ⟨by linarith, by linarith⟩ ⟨hα0, hαπ⟩]
    constructor
    · intro h'; exact ⟨by linarith, by linarith⟩
    · intro h'; linarith [h'.2]

lemma f1_lt (α β γ : ℝ) (hα : α ∈ Set.Icc 0 π) (hβ : β ∈ Set.Icc 0 π) (hγ : γ ∈ Set.Icc 0 π) :
    cos (β + γ) < cos α ↔ α < β + γ ∧ α + β + γ < 2 * π := by
  obtain ⟨hα0, hαπ⟩ := hα; obtain ⟨hβ0, hβπ⟩ := hβ; obtain ⟨hγ0, hγπ⟩ := hγ
  rcases le_or_gt (β + γ) π with h | h
  · rw [strictAntiOn_cos.lt_iff_gt ⟨by linarith, h⟩ ⟨hα0, hαπ⟩]
    constructor
    · intro h'; exact ⟨h', by linarith⟩
    · exact fun h' => h'.1
  · rw [← cos_two_pi_sub, strictAntiOn_cos.lt_iff_gt ⟨by linarith, by linarith⟩ ⟨hα0, hαπ⟩]
    constructor
    · intro h'; exact ⟨by linarith, by linarith⟩
    · intro h'; linarith [h'.2]

lemma f2_le (α β γ : ℝ) (hα : α ∈ Set.Icc 0 π) (hβ : β ∈ Set.Icc 0 π) (hγ : γ ∈ Set.Icc 0 π) :
    cos α ≤ cos (β - γ) ↔ β ≤ α + γ ∧ γ ≤ α + β := by
  obtain ⟨hβ0, hβπ⟩ := hβ; obtain ⟨hγ0, hγπ⟩ := hγ
  rw [← cos_abs (β - γ), strictAntiOn_cos.le_iff_ge hα
    ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩, abs_sub_le_iff]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma f2_lt (α β γ : ℝ) (hα : α ∈ Set.Icc 0 π) (hβ : β ∈ Set.Icc 0 π) (hγ : γ ∈ Set.Icc 0 π) :
    cos α < cos (β - γ) ↔ β < α + γ ∧ γ < α + β := by
  obtain ⟨hβ0, hβπ⟩ := hβ; obtain ⟨hγ0, hγπ⟩ := hγ
  rw [← cos_abs (β - γ), strictAntiOn_cos.lt_iff_gt hα
    ⟨abs_nonneg _, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩, abs_sub_lt_iff]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma quadform (a b c : ℝ) (x : Fin 3 → ℝ) :
    star x ⬝ᵥ (!![1, c, b; c, 1, a; b, a, 1] *ᵥ x)
      = x 0 * (x 0 + c * x 1 + b * x 2) + x 1 * (c * x 0 + x 1 + a * x 2)
        + x 2 * (b * x 0 + a * x 1 + x 2) := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma herm (a b c : ℝ) : (!![1, c, b; c, 1, a; b, a, 1] : Matrix (Fin 3) (Fin 3) ℝ).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

end GS810

open GS810 in
theorem solution (α β γ : ℝ) (hα : α ∈ Set.Icc 0 Real.pi) (hβ : β ∈ Set.Icc 0 Real.pi)
    (hγ : γ ∈ Set.Icc 0 Real.pi) :
    let C : Matrix (Fin 3) (Fin 3) ℝ :=
      !![1, Real.cos γ, Real.cos β; Real.cos γ, 1, Real.cos α; Real.cos β, Real.cos α, 1]
    C.det = (Real.cos α - Real.cos (β + γ)) * (Real.cos (β - γ) - Real.cos α) ∧
    (C.PosSemidef ↔ α ≤ β + γ ∧ β ≤ α + γ ∧ γ ≤ α + β ∧ α + β + γ ≤ 2 * Real.pi) ∧
    (C.PosDef ↔ α < β + γ ∧ β < α + γ ∧ γ < α + β ∧ α + β + γ < 2 * Real.pi) := by
  intro C
  set a := cos α; set b := cos β; set c := cos γ
  have hdet1 : C.det = 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2 := by
    simp only [C, Matrix.det_fin_three]; simp; ring
  have hfac : 1 + 2 * a * b * c - a ^ 2 - b ^ 2 - c ^ 2
      = (a - cos (β + γ)) * (cos (β - γ) - a) := by
    rw [cos_add, cos_sub]
    have h1 := sin_sq_add_cos_sq β; have h2 := sin_sq_add_cos_sq γ
    linear_combination (c ^ 2 - 1) * h1 - sin β ^ 2 * h2
  have hb2 : b ^ 2 ≤ 1 := by simpa [b] using cos_sq_le_one β
  have hc2 : c ^ 2 ≤ 1 := by simpa [c] using cos_sq_le_one γ
  have hsum : 0 ≤ (a - cos (β + γ)) + (cos (β - γ) - a) := by
    have : (a - cos (β + γ)) + (cos (β - γ) - a) = 2 * sin β * sin γ := by
      rw [cos_add, cos_sub]; ring
    rw [this]
    have := sin_nonneg_of_nonneg_of_le_pi hβ.1 hβ.2
    have := sin_nonneg_of_nonneg_of_le_pi hγ.1 hγ.2
    positivity
  have hdetle : 0 ≤ C.det ↔ (α ≤ β + γ ∧ β ≤ α + γ ∧ γ ≤ α + β ∧ α + β + γ ≤ 2 * π) := by
    rw [hdet1, hfac]
    have e1 := f1_le α β γ hα hβ hγ; have e2 := f2_le α β γ hα hβ hγ
    constructor
    · intro h
      have p1 : 0 ≤ a - cos (β + γ) := by
        by_contra hn; push Not at hn; nlinarith
      have p2 : 0 ≤ cos (β - γ) - a := by
        by_contra hn; push Not at hn; nlinarith
      obtain ⟨q1, q2⟩ := e1.mp (by linarith); obtain ⟨q3, q4⟩ := e2.mp (by linarith)
      exact ⟨q1, q3, q4, q2⟩
    · rintro ⟨q1, q3, q4, q2⟩
      have := e1.mpr ⟨q1, q2⟩; have := e2.mpr ⟨q3, q4⟩
      apply mul_nonneg <;> linarith
  have hdetlt : 0 < C.det ↔ (α < β + γ ∧ β < α + γ ∧ γ < α + β ∧ α + β + γ < 2 * π) := by
    rw [hdet1, hfac]
    have e1 := f1_lt α β γ hα hβ hγ; have e2 := f2_lt α β γ hα hβ hγ
    constructor
    · intro h
      have p1 : 0 < a - cos (β + γ) := by
        by_contra hn; push Not at hn; nlinarith
      have p2 : 0 < cos (β - γ) - a := by
        by_contra hn; push Not at hn; nlinarith
      obtain ⟨q1, q2⟩ := e1.mp (by linarith); obtain ⟨q3, q4⟩ := e2.mp (by linarith)
      exact ⟨q1, q3, q4, q2⟩
    · rintro ⟨q1, q3, q4, q2⟩
      have := e1.mpr ⟨q1, q2⟩; have := e2.mpr ⟨q3, q4⟩
      apply mul_pos <;> linarith
  refine ⟨hdet1.trans hfac, ?_, ?_⟩
  · rw [← hdetle]
    constructor
    · intro h; exact h.det_nonneg
    · intro h
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (herm a b c) fun x => ?_
      rw [quadform]
      exact quad_nonneg a b c _ _ _ hb2 hc2 (hdet1 ▸ h)
  · rw [← hdetlt]
    constructor
    · intro h; exact h.det_pos
    · intro h
      refine Matrix.PosDef.of_dotProduct_mulVec_pos (herm a b c) fun x hx => ?_
      rw [quadform]
      refine quad_pos a b c _ _ _ hc2 (hdet1 ▸ h) ?_
      rintro ⟨h0, h1, h2⟩
      apply hx; ext i; fin_cases i <;> simp [h0, h1, h2]
