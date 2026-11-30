-- Prove2me | solution 1 for FoundationsML.MultiClass.concave_quadratic_line_search_improvement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:06:52.449262+00:00
-- url     : https://prove2.me/submissions/2c905264-9d54-4e16-8873-5be32d25a973

import Mathlib

open Matrix Finset

namespace TJLAux

lemma dot_symm {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (hJs : Jᵀ = J) (u v : Fin m → ℝ) :
    u ⬝ᵥ (J *ᵥ v) = v ⬝ᵥ (J *ᵥ u) := by
  simp only [dotProduct, mulVec, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have : J j i = J i j := by rw [← transpose_apply J i j, hJs]
  rw [this]; ring

end TJLAux

open TJLAux

theorem solution {m : ℕ} (J : Matrix (Fin m) (Fin m) ℝ) (hJs : Jᵀ = J)
    (hJ : ∀ v : Fin m → ℝ, 0 ≤ v ⬝ᵥ (J *ᵥ v)) (h α₀ η : Fin m → ℝ) :
    let Θ : (Fin m → ℝ) → ℝ := fun α => -(1 / 2) * (α ⬝ᵥ (J *ᵥ α)) + h ⬝ᵥ α
    -- the directional derivative `⟨∇Θ(α₀), η⟩` and the curvature `η'Jη`
    let g : ℝ := (h - J *ᵥ α₀) ⬝ᵥ η
    let q : ℝ := η ⬝ᵥ (J *ᵥ η)
    BddAbove (Set.range Θ) → 0 < g →
    -- the gain along the ray
    (∀ β : ℝ, Θ (α₀ + β • η) - Θ α₀ = β * (g - β / 2 * q)) ∧
    0 < q ∧
    -- Lemma 10
    IsGreatest {d | ∃ β : ℝ, 0 < β ∧ d = Θ (α₀ + β • η) - Θ α₀} (g ^ 2 / (2 * q)) ∧
    -- Corollary 12
    (∀ D : ℝ, 0 < D →
      IsGreatest {d | ∃ β : ℝ, 0 < β ∧ β ≤ D ∧ d = Θ (α₀ + β • η) - Θ α₀}
        (if g ≤ D * q then g ^ 2 / (2 * q) else D * g - D ^ 2 / 2 * q) ∧
      1 / 2 * min D (g / q) * g ≤ (if g ≤ D * q then g ^ 2 / (2 * q) else D * g - D ^ 2 / 2 * q)) ∧
    -- Corollaries 11 and 13: for a coordinate direction the quantities are a partial derivative
    -- and a diagonal entry
    (∀ r : Fin m, η = Pi.single r 1 → g = (h - J *ᵥ α₀) r ∧ q = J r r) := by
  intro Θ g q hbdd hg
  have hgain : ∀ β : ℝ, Θ (α₀ + β • η) - Θ α₀ = β * (g - β / 2 * q) := by
    intro β
    have hs := dot_symm J hJs α₀ η
    simp only [Θ, g, q, mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, sub_dotProduct, smul_eq_mul]
    rw [hs, dotProduct_comm (J *ᵥ α₀) η, dotProduct_comm h η]
    ring
  have hq0 : 0 ≤ q := hJ η
  have hq : 0 < q := by
    rcases eq_or_lt_of_le hq0 with h0 | h0
    · exfalso
      obtain ⟨B, hB⟩ := hbdd
      set β := (B - Θ α₀ + 1) / g
      have h1 := hB ⟨α₀ + β • η, rfl⟩
      have h2 := hgain β
      rw [← h0] at h2
      have : β * (g - β / 2 * 0) = B - Θ α₀ + 1 := by
        simp only [β]; field_simp; ring
      linarith
    · exact h0
  have hle : ∀ β : ℝ, β * (g - β / 2 * q) ≤ g ^ 2 / (2 * q) := by
    intro β
    rw [le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (q * β - g)]
  have hstar : (g / q) * (g - g / q / 2 * q) = g ^ 2 / (2 * q) := by field_simp; ring
  refine ⟨hgain, hq, ⟨⟨g / q, by positivity, by rw [hgain, hstar]⟩, ?_⟩, fun D hD => ?_, ?_⟩
  · rintro d ⟨β, -, rfl⟩
    rw [hgain]; exact hle β
  · split_ifs with hc
    · refine ⟨⟨⟨g / q, by positivity, by rw [div_le_iff₀ hq]; linarith, by rw [hgain, hstar]⟩,
        ?_⟩, ?_⟩
      · rintro d ⟨β, -, -, rfl⟩
        rw [hgain]; exact hle β
      · have : min D (g / q) ≤ g / q := min_le_right _ _
        have e : g ^ 2 / (2 * q) = 1 / 2 * (g / q) * g := by field_simp
        rw [e]; nlinarith
    · push Not at hc
      refine ⟨⟨⟨D, hD, le_rfl, by rw [hgain]; ring⟩, ?_⟩, ?_⟩
      · rintro d ⟨β, hβ, hβD, rfl⟩
        rw [hgain]
        nlinarith [mul_nonneg (sub_nonneg.2 hβD) (by nlinarith : (0 : ℝ) ≤ g - (D + β) / 2 * q)]
      · have : min D (g / q) ≤ D := min_le_left _ _
        have hDq : D ^ 2 * q ≤ D * g := by nlinarith
        nlinarith
  · intro r hr
    subst hr
    constructor
    · simp [g, dotProduct, Pi.single_apply]
    · simp [q, dotProduct, mulVec, Pi.single_apply]
