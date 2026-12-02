-- Prove2me | solution 1 for BeckTeboulleMD.EMDA.step_size_optimization
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T00:12:32.668552+00:00
-- url     : https://prove2.me/submissions/8240a1f0-db8e-4be8-97ce-621a0591c25a

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

open Matrix
namespace BeckTeboulleMD.EMDA

/-- **Proposition 4.1 — optimal step sizes (corrected: requires `D⁻¹b > 0`).**
Beck & Teboulle, *Mirror descent and nonlinear projected subgradient methods for convex
optimization*, Oper. Res. Lett. 31 (2003), §4, Proposition 4.1,
printed p. 172 (PDF p. 6): "Given c > 0, b ∈ ℝ^d_{++} and D a symmetric positive definite matrix
one has inf_{z∈ℝ^d_{++}} [c + (2σ)⁻¹ zᵀDz] / (bᵀz) = √(2c / (σ bᵀD⁻¹b)) with optimal solution
z* = √(2cσ / bᵀD⁻¹b) D⁻¹b."

The conclusion has two parts: the value `√(2c/(σ bᵀD⁻¹b))` is the least element of the set of
values of the ratio over `z ∈ ℝ^d_{++}` (so the infimum is a minimum), and `z*` lies in
`ℝ^d_{++}` and attains it.

**Formalization Note.** The hypothesis `∀ i, 0 < (D⁻¹ *ᵥ b) i` is a correction: without it the
printed statement is false (`d = 2`, `σ = c = 1`, `b = (1, 1/10)`, `D = [[1, 9/10], [9/10, 1]]`:
the claimed value is `≈ 0.677` but every `z > 0` gives a ratio `≥ 2/√2.02 ≈ 1.407`). It holds in
the paper's only use, `D = L_f² I`, `b = e`. `σ > 0` is the paper's standing strong convexity
parameter. `Matrix.PosDef` over `ℝ` includes symmetry. For `d = 0` both sides are `0` by Lean's
`a / 0 = 0` and the statement holds trivially. -/
theorem _root_.solution {d : ℕ} (c σ : ℝ) (hc : 0 < c) (hσ : 0 < σ)
    (b : Fin d → ℝ) (hb : ∀ i, 0 < b i) (D : Matrix (Fin d) (Fin d) ℝ) (hD : D.PosDef)
    (hDb : ∀ i, 0 < (D⁻¹ *ᵥ b) i) :
    IsLeast {v : ℝ | ∃ z : Fin d → ℝ, (∀ i, 0 < z i) ∧
        v = (c + (2 * σ)⁻¹ * (z ⬝ᵥ (D *ᵥ z))) / (b ⬝ᵥ z)}
      (Real.sqrt (2 * c / (σ * (b ⬝ᵥ (D⁻¹ *ᵥ b))))) ∧
    (∀ i, 0 < (Real.sqrt (2 * c * σ / (b ⬝ᵥ (D⁻¹ *ᵥ b))) • (D⁻¹ *ᵥ b)) i) ∧
    (c + (2 * σ)⁻¹ * ((Real.sqrt (2 * c * σ / (b ⬝ᵥ (D⁻¹ *ᵥ b))) • (D⁻¹ *ᵥ b)) ⬝ᵥ
        (D *ᵥ (Real.sqrt (2 * c * σ / (b ⬝ᵥ (D⁻¹ *ᵥ b))) • (D⁻¹ *ᵥ b))))) /
        (b ⬝ᵥ (Real.sqrt (2 * c * σ / (b ⬝ᵥ (D⁻¹ *ᵥ b))) • (D⁻¹ *ᵥ b))) =
      Real.sqrt (2 * c / (σ * (b ⬝ᵥ (D⁻¹ *ᵥ b))))  := by
  classical
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    simp [IsLeast, lowerBounds, dotProduct]
  have hdet : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).1 hD.isUnit
  set w : Fin d → ℝ := D⁻¹ *ᵥ b with hw
  have hDw : D *ᵥ w = b := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hsymm : ∀ u v : Fin d → ℝ, u ⬝ᵥ (D *ᵥ v) = (D *ᵥ u) ⬝ᵥ v := by
    intro u v
    have hDs : Dᵀ = D := by
      have := hD.isHermitian.eq
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hDs]
  set β : ℝ := b ⬝ᵥ w with hβ
  have hwpos : 0 < β := by
    have hne : w ≠ 0 := by
      intro h0
      have := hDb ⟨0, hd⟩
      simp [h0] at this
    have := hD.dotProduct_mulVec_pos hne
    have e : w ⬝ᵥ (D *ᵥ w) = β := by
      rw [hDw, hβ]
      exact dotProduct_comm _ _
    have hs : star w = w := by funext i; simp
    rw [hs, e] at this
    exact this
  have hCS : ∀ z : Fin d → ℝ, (b ⬝ᵥ z) ^ 2 ≤ β * (z ⬝ᵥ (D *ᵥ z)) := by
    intro z
    set t : ℝ := (b ⬝ᵥ z) / β with ht
    have hnn := hD.posSemidef.dotProduct_mulVec_nonneg (z - t • w)
    have e1 : (z - t • w) ⬝ᵥ (D *ᵥ (z - t • w)) = z ⬝ᵥ (D *ᵥ z) - 2 * t * (b ⬝ᵥ z) + t ^ 2 * β := by
      have h1 : z ⬝ᵥ (D *ᵥ w) = b ⬝ᵥ z := by rw [hDw]; exact dotProduct_comm _ _
      have h2 : w ⬝ᵥ (D *ᵥ z) = b ⬝ᵥ z := by rw [hsymm, hDw]
      have h3 : w ⬝ᵥ (D *ᵥ w) = β := by rw [hDw, hβ]; exact dotProduct_comm _ _
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, h1, h2, h3]
      ring
    simp only [star_trivial] at hnn
    rw [e1] at hnn
    have : t * β = b ⬝ᵥ z := by rw [ht]; field_simp
    have h4 : 0 ≤ z ⬝ᵥ (D *ᵥ z) - (b ⬝ᵥ z) ^ 2 / β := by
      have : (b ⬝ᵥ z) ^ 2 / β = 2 * t * (b ⬝ᵥ z) - t ^ 2 * β := by
        rw [ht]; field_simp; ring
      linarith
    have := mul_nonneg hwpos.le h4
    rw [mul_sub, mul_div_cancel₀ _ hwpos.ne'] at this
    linarith
  set R : ℝ := Real.sqrt (2 * c / (σ * β)) with hR
  set lam : ℝ := Real.sqrt (2 * c * σ / β) with hlam
  have hR2 : R ^ 2 = 2 * c / (σ * β) := Real.sq_sqrt (by positivity)
  have hl2 : lam ^ 2 = 2 * c * σ / β := Real.sq_sqrt (by positivity)
  have hRpos : 0 < R := Real.sqrt_pos.2 (by positivity)
  have hlpos : 0 < lam := Real.sqrt_pos.2 (by positivity)
  have hRl : R * lam * β = 2 * c := by
    have : (R * lam) ^ 2 = (2 * c / β) ^ 2 := by
      rw [mul_pow, hR2, hl2]; field_simp
    have h0 : 0 ≤ R * lam := by positivity
    have h5 : R * lam = 2 * c / β := by
      have := (sq_eq_sq₀ h0 (by positivity)).1 this
      exact this
    rw [h5]; field_simp
  have hzpos : ∀ i, 0 < (lam • w) i := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_pos hlpos (hDb i)
  have hval : (c + (2 * σ)⁻¹ * ((lam • w) ⬝ᵥ (D *ᵥ (lam • w)))) / (b ⬝ᵥ (lam • w)) = R := by
    have h3 : w ⬝ᵥ (D *ᵥ w) = β := by rw [hDw, hβ]; exact dotProduct_comm _ _
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, h3]
    have : b ⬝ᵥ w = β := rfl
    rw [this]
    rw [div_eq_iff (by positivity)]
    have : lam * (lam * β) = lam ^ 2 * β := by ring
    rw [this, hl2]
    field_simp
    nlinarith [hRl]
  refine ⟨⟨⟨lam • w, hzpos, hval.symm⟩, ?_⟩, hzpos, hval⟩
  rintro v ⟨z, hz, rfl⟩
  have hs : 0 < b ⬝ᵥ z := by
    unfold dotProduct
    exact Finset.sum_pos (fun i _ => mul_pos (hb i) (hz i)) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  rw [le_div_iff₀ hs]
  have h1 := hCS z
  have h2 : (b ⬝ᵥ z) ^ 2 / β ≤ z ⬝ᵥ (D *ᵥ z) := by rw [div_le_iff₀ hwpos]; linarith
  have h3 : 0 ≤ (b ⬝ᵥ z - σ * β * R) ^ 2 := sq_nonneg _
  have hc2 : c = R ^ 2 * (σ * β) / 2 := by rw [hR2]; field_simp
  have hmain : R * (b ⬝ᵥ z) ≤ c + (2 * σ)⁻¹ * ((b ⬝ᵥ z) ^ 2 / β) := by
    have : c + (2 * σ)⁻¹ * ((b ⬝ᵥ z) ^ 2 / β) - R * (b ⬝ᵥ z) = (b ⬝ᵥ z - σ * β * R) ^ 2 / (2 * σ * β) := by
      rw [hc2]; field_simp; ring
    have h6 : 0 ≤ (b ⬝ᵥ z - σ * β * R) ^ 2 / (2 * σ * β) := by positivity
    linarith
  have hDz : (2 * σ)⁻¹ * ((b ⬝ᵥ z) ^ 2 / β) ≤ (2 * σ)⁻¹ * (z ⬝ᵥ (D *ᵥ z)) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith


end BeckTeboulleMD.EMDA

