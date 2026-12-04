-- Prove2me | solution 1 for StabTestMem.tv_le_of_avg_likelihood
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T23:46:05.015091+00:00
-- url     : https://prove2.me/submissions/ef48adf5-b19d-430c-9409-763c0200d052

import Mathlib

namespace StabTestMemAux

/-- Probability vectors accepted by the test `D` with probability at least `2/3`. -/
def C {Ω : Type*} (D : Ω → ℝ) : Set (Ω → ℝ) :=
  {P | (∀ x, 0 ≤ P x) ∧ HasSum P 1 ∧ (2 / 3 : ℝ) ≤ ∑' x, D x * P x}

theorem summable_mul {Ω : Type*} (D P : Ω → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1)
    (hP0 : ∀ x, 0 ≤ P x) (hP : Summable P) : Summable fun x => D x * P x :=
  Summable.of_nonneg_of_le (fun x => mul_nonneg (hD x).1 (hP0 x))
    (fun x => by nlinarith [hD x, hP0 x]) hP

theorem convex_C {Ω : Type*} (D : Ω → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) : Convex ℝ (C D) := by
  intro P hP Q hQ a b ha hb hab
  obtain ⟨hP0, hP1, hP2⟩ := hP
  obtain ⟨hQ0, hQ1, hQ2⟩ := hQ
  have hsP := summable_mul D P hD hP0 hP1.summable
  have hsQ := summable_mul D Q hD hQ0 hQ1.summable
  refine ⟨fun x => ?_, ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hP0 x)) (mul_nonneg hb (hQ0 x))
  · have h := (hP1.mul_left a).add (hQ1.mul_left b)
    rw [mul_one, mul_one, hab] at h
    exact h
  · have e : ∑' x, D x * (a • P + b • Q) x = a * ∑' x, D x * P x + b * ∑' x, D x * Q x := by
      have h : ∀ x, D x * (a • P + b • Q) x = a * (D x * P x) + b * (D x * Q x) := fun x => by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [h]
      rw [Summable.tsum_add (hsP.mul_left a) (hsQ.mul_left b), tsum_mul_left, tsum_mul_left]
    rw [e]
    linarith [mul_le_mul_of_nonneg_left hP2 ha, mul_le_mul_of_nonneg_left hQ2 hb]

theorem mem_C {Ω : Type*} (Ps : Set (Ω → ℝ)) (hPs : ∀ P ∈ Ps, (∀ x, 0 ≤ P x) ∧ HasSum P 1)
    (D : Ω → ℝ) (hD : ∀ x, 0 ≤ D x ∧ D x ≤ 1) (hacc : ∀ P ∈ Ps, (2 / 3 : ℝ) ≤ ∑' x, D x * P x)
    (μ : Ω → ℝ) (hμ : μ ∈ convexHull ℝ Ps) : μ ∈ C D :=
  convexHull_min (fun P hP => show P ∈ C D from ⟨(hPs P hP).1, (hPs P hP).2, hacc P hP⟩) (convex_C D hD) hμ

theorem prob_of_hull {Ω : Type*} (Ps : Set (Ω → ℝ))
    (hPs : ∀ P ∈ Ps, (∀ x, 0 ≤ P x) ∧ HasSum P 1) (μ : Ω → ℝ) (hμ : μ ∈ convexHull ℝ Ps) :
    (∀ x, 0 ≤ μ x) ∧ HasSum μ 1 := by
  have h := mem_C Ps hPs (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
    (fun P hP => by
      have : ∑' x, (1 : ℝ) * P x = 1 := by simp_rw [one_mul]; exact (hPs P hP).2.tsum_eq
      rw [this]; norm_num) μ hμ
  exact ⟨h.1, h.2.1⟩

theorem key {Ω : Type*} (μ₁ μ₂ : Ω → ℝ) (h10 : ∀ x, 0 ≤ μ₁ x) (h11 : HasSum μ₁ 1)
    (h20 : ∀ x, 0 ≤ μ₂ x) (h21 : HasSum μ₂ 1) (α : ℝ)
    (hα : ∑' x, μ₁ x * |μ₂ x / μ₁ x - 1| ≤ α) :
    Summable (fun x => |μ₁ x - μ₂ x|) ∧ ∑' x, |μ₁ x - μ₂ x| ≤ 2 * α ∧ 0 ≤ α ∧
      ∑' x, |μ₁ x - μ₂ x| ≤ 2 := by
  let g : Ω → ℝ := fun x => μ₁ x * |μ₂ x / μ₁ x - 1|
  have hg0 : ∀ x, 0 ≤ g x := fun x => mul_nonneg (h10 x) (abs_nonneg _)
  have hgeq : ∀ x, μ₁ x ≠ 0 → g x = |μ₂ x - μ₁ x| := by
    intro x hx
    have hpos : 0 < μ₁ x := lt_of_le_of_ne (h10 x) (Ne.symm hx)
    simp only [g]
    rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
    congr 1
    field_simp
  have habsle : ∀ x, |μ₁ x - μ₂ x| ≤ μ₁ x + μ₂ x := fun x => by
    rw [abs_le]; constructor <;> linarith [h10 x, h20 x]
  have hgle : ∀ x, g x ≤ μ₁ x + μ₂ x := by
    intro x
    by_cases hx : μ₁ x = 0
    · simp only [g, hx, zero_mul]; linarith [h20 x]
    · rw [hgeq x hx, abs_sub_comm]; exact habsle x
  have hsum12 : HasSum (fun x => μ₁ x + μ₂ x) (1 + 1) := h11.add h21
  have hsg : Summable g := Summable.of_nonneg_of_le hg0 hgle hsum12.summable
  have hsabs : Summable (fun x => |μ₁ x - μ₂ x|) :=
    Summable.of_nonneg_of_le (fun x => abs_nonneg _) habsle hsum12.summable
  have hpt : ∀ x, |μ₁ x - μ₂ x| ≤ 2 * g x + (μ₂ x - μ₁ x) := by
    intro x
    by_cases hx : μ₁ x = 0
    · simp only [g, hx, zero_mul, zero_sub, abs_neg, abs_of_nonneg (h20 x)]; linarith
    · rw [hgeq x hx, abs_sub_comm]
      linarith [neg_abs_le (μ₂ x - μ₁ x)]
  have hrhs : HasSum (fun x => 2 * g x + (μ₂ x - μ₁ x)) (2 * (∑' x, g x) + (1 - 1)) :=
    (hsg.hasSum.mul_left 2).add (h21.sub h11)
  have h1 : ∑' x, |μ₁ x - μ₂ x| ≤ 2 * (∑' x, g x) + (1 - 1) := hasSum_le hpt hsabs.hasSum hrhs
  have hgα : ∑' x, g x ≤ α := hα
  have hg00 : 0 ≤ ∑' x, g x := tsum_nonneg hg0
  have h2 : ∑' x, |μ₁ x - μ₂ x| ≤ 1 + 1 := hasSum_le habsle hsabs.hasSum hsum12
  exact ⟨hsabs, by linarith, by linarith, by linarith⟩

end StabTestMemAux

theorem solution {Ω : Type*} (P₁ P₂ : Set (Ω → ℝ))
    (hP₁ : ∀ P ∈ P₁, (∀ x, 0 ≤ P x) ∧ HasSum P 1) (hP₂ : ∀ P ∈ P₂, (∀ x, 0 ≤ P x) ∧ HasSum P 1)
    (μ₁ μ₂ : Ω → ℝ) (hμ₁ : μ₁ ∈ convexHull ℝ P₁) (hμ₂ : μ₂ ∈ convexHull ℝ P₂) (α : ℝ)
    (hα : ∑' x, μ₁ x * |μ₂ x / μ₁ x - 1| ≤ α) :
    (1 / 2 : ℝ) * ∑' x, |μ₁ x - μ₂ x| ≤ 2 * Real.sqrt α ∧
      (α ≤ 1 / 36 → ¬ ∃ D : Ω → ℝ, (∀ x, 0 ≤ D x ∧ D x ≤ 1) ∧
        (∀ P ∈ P₁, (2 / 3 : ℝ) ≤ ∑' x, D x * P x) ∧
        (∀ P ∈ P₂, (2 / 3 : ℝ) ≤ ∑' x, (1 - D x) * P x)) := by
  obtain ⟨h10, h11⟩ := StabTestMemAux.prob_of_hull P₁ hP₁ μ₁ hμ₁
  obtain ⟨h20, h21⟩ := StabTestMemAux.prob_of_hull P₂ hP₂ μ₂ hμ₂
  obtain ⟨hsabs, hle, hα0, hle2⟩ := StabTestMemAux.key μ₁ μ₂ h10 h11 h20 h21 α hα
  have hT0 : 0 ≤ ∑' x, |μ₁ x - μ₂ x| := tsum_nonneg fun x => abs_nonneg _
  refine ⟨?_, ?_⟩
  · set TV : ℝ := (1 / 2 : ℝ) * ∑' x, |μ₁ x - μ₂ x| with hTV
    have hTV0 : 0 ≤ TV := by positivity
    have hTVα : TV ≤ α := by rw [hTV]; linarith
    have hTV1 : TV ≤ 1 := by rw [hTV]; linarith
    have hsq : TV ^ 2 ≤ α := by nlinarith
    calc TV = Real.sqrt (TV ^ 2) := (Real.sqrt_sq hTV0).symm
      _ ≤ Real.sqrt α := Real.sqrt_le_sqrt hsq
      _ ≤ 2 * Real.sqrt α := by linarith [Real.sqrt_nonneg α]
  · rintro hα36 ⟨D, hD, hacc1, hacc2⟩
    have m1 := (StabTestMemAux.mem_C P₁ hP₁ D hD hacc1 μ₁ hμ₁).2.2
    have hD' : ∀ x, 0 ≤ 1 - D x ∧ 1 - D x ≤ 1 := fun x => ⟨by linarith [(hD x).2], by linarith [(hD x).1]⟩
    have m2 := (StabTestMemAux.mem_C P₂ hP₂ (fun x => 1 - D x) hD' hacc2 μ₂ hμ₂).2.2
    have sD1 := StabTestMemAux.summable_mul D μ₁ hD h10 h11.summable
    have sD2 := StabTestMemAux.summable_mul D μ₂ hD h20 h21.summable
    have e2 : ∑' x, (1 - D x) * μ₂ x = 1 - ∑' x, D x * μ₂ x := by
      have hfun : (fun x => (1 - D x) * μ₂ x) = fun x => μ₂ x - D x * μ₂ x := by
        funext x; ring
      rw [hfun]
      exact (h21.sub sD2.hasSum).tsum_eq
    rw [e2] at m2
    have hpt : ∀ x, D x * μ₁ x - D x * μ₂ x ≤ |μ₁ x - μ₂ x| := fun x => by
      calc D x * μ₁ x - D x * μ₂ x = D x * (μ₁ x - μ₂ x) := by ring
        _ ≤ D x * |μ₁ x - μ₂ x| := mul_le_mul_of_nonneg_left (le_abs_self _) (hD x).1
        _ ≤ 1 * |μ₁ x - μ₂ x| := mul_le_mul_of_nonneg_right (hD x).2 (abs_nonneg _)
        _ = |μ₁ x - μ₂ x| := one_mul _
    have h3 : (∑' x, D x * μ₁ x) - ∑' x, D x * μ₂ x ≤ ∑' x, |μ₁ x - μ₂ x| :=
      hasSum_le hpt (sD1.hasSum.sub sD2.hasSum) hsabs.hasSum
    linarith
