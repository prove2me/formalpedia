-- Prove2me | solution 1 for RegevRecon.parity_rule
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:30:17.246788+00:00
-- url     : https://prove2.me/submissions/fa806e9f-d3c6-4f96-b8f2-4084b2266ec9

import Mathlib
import Definitions.hex_8e.hex_db.Def_RegevRecon_BPQMUnitaries

open RegevRecon

lemma RegevRecon_parity_zeta_add {p : ℕ} [Fact p.Prime] (x y : ZMod p) :
    zeta (x + y) = zeta x * zeta y := by
  have h : ∀ z : ZMod p, zeta z = ((ZMod.toCircle z : Circle) : ℂ) := fun z => by
    rw [ZMod.toCircle_apply]; rfl
  rw [h, h, h, AddChar.map_add_eq_mul, Circle.coe_mul]

lemma RegevRecon_parity_act {p : ℕ} [Fact p.Prime] (ψ : EuclideanSpace ℂ (ZMod p × ZMod p))
    (a s : ZMod p) : qditAct Vpar ψ (a, s) = ψ (a, a + s) := by
  show (Matrix.mulVec Vpar (WithLp.ofLp ψ)) (a, s) = _
  simp only [Matrix.mulVec, dotProduct, Vpar, Matrix.of_apply]
  rw [Finset.sum_eq_single (a, a + s)]
  · simp
  · rintro ⟨x1, x2⟩ _ hx
    simp only [ite_mul, one_mul, zero_mul]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    apply hx
    subst h1
    simp [h2]
  · simp

lemma RegevRecon_parity_unitary {p : ℕ} [Fact p.Prime] :
    (Vpar : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ) ∈ Matrix.unitaryGroup _ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨y1, y2⟩ ⟨z1, z2⟩
  simp only [Matrix.mul_apply, Matrix.star_apply, Vpar, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (y1, y2 + y1)]
  · by_cases h : (y1, y2) = (z1, z2)
    · simp only [Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp
    · rw [if_neg h]
      simp only [Prod.mk.injEq] at h
      simp only [add_sub_cancel_right, and_self, if_true, one_mul]
      split_ifs with h2
      · exact absurd ⟨h2.1.symm, by rw [h2.2]⟩ h
      · simp
  · rintro ⟨x1, x2⟩ _ hx
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    apply hx
    subst h1
    simp [h2]
  · simp

theorem solution {p : ℕ} [Fact p.Prime] (μ ν : Vec p) (hμ : IsProbVec μ) (hν : IsProbVec ν)
    (d₁ d₂ : ZMod p) :
    (Vpar : Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ) ∈ Matrix.unitaryGroup _ ℂ ∧
      (∀ a s : ZMod p,
        qditAct Vpar (qditTensor (messageState μ d₁) (messageState ν d₂)) (a, s) =
          zeta (-(s * d₂)) * (((Real.sqrt (μ a * ν (a + s)) : ℝ) : ℂ) * zeta (-(a * (d₁ + d₂))))) ∧
      ∀ a s : ZMod p,
        qditAct Vpar (qditTensor (messageState μ d₁) (messageState ν d₂)) (a, s) =
          ((Real.sqrt (parityProb μ ν s) : ℝ) : ℂ) * zeta (-(s * d₂)) *
            messageState (parityVec μ ν s) (d₁ + d₂) a := by
  have h2 : ∀ a s : ZMod p,
      qditAct Vpar (qditTensor (messageState μ d₁) (messageState ν d₂)) (a, s) =
        zeta (-(s * d₂)) * (((Real.sqrt (μ a * ν (a + s)) : ℝ) : ℂ) *
          zeta (-(a * (d₁ + d₂)))) := by
    intro a s
    rw [RegevRecon_parity_act]
    show ((Real.sqrt (μ a) : ℝ) : ℂ) * zeta (-(a * d₁)) *
        (((Real.sqrt (ν (a + s)) : ℝ) : ℂ) * zeta (-((a + s) * d₂))) = _
    have hz : zeta (-((a + s) * d₂)) * zeta (-(a * d₁)) =
        zeta (-(s * d₂)) * zeta (-(a * (d₁ + d₂))) := by
      rw [← RegevRecon_parity_zeta_add, ← RegevRecon_parity_zeta_add]; congr 1; ring
    rw [Real.sqrt_mul (hμ.1 a), Complex.ofReal_mul]
    linear_combination (((Real.sqrt (μ a) : ℝ) : ℂ) * ((Real.sqrt (ν (a + s)) : ℝ) : ℂ)) * hz
  refine ⟨RegevRecon_parity_unitary, h2, ?_⟩
  intro a s
  rw [h2]
  show _ = _ * _ * (((Real.sqrt (parityVec μ ν s a) : ℝ) : ℂ) * zeta (-(a * (d₁ + d₂))))
  have key : Real.sqrt (parityProb μ ν s) * Real.sqrt (parityVec μ ν s a) =
      Real.sqrt (μ a * ν (a + s)) := by
    have hπ : 0 ≤ parityProb μ ν s :=
      Finset.sum_nonneg fun b _ => mul_nonneg (hμ.1 b) (hν.1 _)
    rcases hπ.eq_or_lt with h0 | hpos
    · have hz : μ a * ν (a + s) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_nonneg (hμ.1 b) (hν.1 _))).1
          h0.symm a (Finset.mem_univ a)
      simp [← h0, hz]
    · rw [← Real.sqrt_mul hπ, parityVec, mul_div_cancel₀ _ hpos.ne']
  rw [← key, Complex.ofReal_mul]
  ring
