-- Prove2me | solution 1 for FRBSplitting.ThreeOp.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:54:10.020671+00:00
-- url     : https://prove2.me/submissions/4563a22c-8e4c-47e2-9fc0-b3bb0e091a2e

import Mathlib
import Definitions.hex_a9.hex_a1.Def_ThreeOpSplitting_Accel_MonotoneOperators
import Definitions.hex_da.hex_6c.Def_FRBSplitting_ThreeOp_Setting
open InnerProductSpace ThreeOpSplitting.Accel

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (A : H → Set H) (B C : H → H) (J : ℝ → H → H) (L₁ L₂ lam : ℝ)
    (hA : IsMonotoneOp A)
    (hJ : IsResolventFamily A J)
    (hBm : IsMonotoneFun B)
    (hL₁ : 0 ≤ L₁) (hBL : IsLipschitzOp L₁ B)
    (hL₂ : 0 < L₂) (hC : IsCocoercive L₂⁻¹ C)
    (hlam0 : 0 < lam) (hlam1 : lam < 2 / (4 * L₁ + L₂))
    (x : ℕ → H) (hrun : FRBSplitting.ThreeOp.IsThreeOpRun J B C lam x)
    (xs : H) (hxs : xs ∈ FRBSplitting.Weak.zeroSet A (fun y => B y + C y)) :
    ∃ ε > 0, ∀ k : ℕ,
      ‖x (k + 2) - xs‖ ^ 2 + 2 * lam * ⟪B (x (k + 2)) - B (x (k + 1)), xs - x (k + 2)⟫_ℝ
          + (lam * L₁ + ε) * ‖x (k + 2) - x (k + 1)‖ ^ 2
        ≤ ‖x (k + 1) - xs‖ ^ 2 + 2 * lam * ⟪B (x (k + 1)) - B (x k), xs - x (k + 1)⟫_ℝ
          + lam * L₁ * ‖x (k + 1) - x k‖ ^ 2 := by
  have hpos : 0 < 4 * L₁ + L₂ := by linarith
  have hlam2 : lam * (4 * L₁ + L₂) < 2 := by
    rwa [lt_div_iff₀ hpos] at hlam1
  refine ⟨1 - 2 * lam * L₁ - lam * L₂ / 2, by nlinarith, fun k => ?_⟩
  set a := x (k + 2)
  set b := x (k + 1)
  set c := x k
  set p := xs
  set w := b - (2 * lam) • B b + lam • B c - lam • C b
  have ha : a = J lam w := hrun k
  have hres : lam⁻¹ • (w - a) ∈ A a := by rw [ha]; exact hJ lam hlam0 w
  have hp : -(B p + C p) ∈ A p := hxs
  have hmon := hA a p _ _ hres hp
  have hvec : lam • (lam⁻¹ • (w - a) - -(B p + C p))
      = (b - a) - lam • ((B b - B p) + (B b - B c) + (C b - C p)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hlam0.ne', one_smul]
    simp only [w]; module
  -- F1: monotonicity of A at (a, p), scaled by lam
  have F1 : 0 ≤ ⟪a - b, p - a⟫_ℝ + lam * ⟪B b - B p, p - a⟫_ℝ + lam * ⟪B b - B c, p - a⟫_ℝ
      + lam * ⟪C b - C p, p - a⟫_ℝ := by
    have h := mul_nonneg hlam0.le hmon
    rw [← inner_smul_right, hvec] at h
    have e : ⟪a - p, (b - a) - lam • ((B b - B p) + (B b - B c) + (C b - C p))⟫_ℝ
        = ⟪a - b, p - a⟫_ℝ + lam * ⟪B b - B p, p - a⟫_ℝ + lam * ⟪B b - B c, p - a⟫_ℝ
          + lam * ⟪C b - C p, p - a⟫_ℝ := by
      have e1 : a - b = -(b - a) := by abel
      have e2 : p - a = -(a - p) := by abel
      rw [e1, e2]
      simp only [inner_neg_right, inner_sub_right, inner_add_right,
        inner_smul_right, real_inner_comm (a - p)]
      ring
    linarith
  -- F2: polarization
  have F2 : ‖b - p‖ ^ 2 = ‖a - p‖ ^ 2 + ‖a - b‖ ^ 2 + 2 * ⟪a - b, p - a⟫_ℝ := by
    have e : b - p = -((a - b) + (p - a)) := by abel
    rw [e, norm_neg, norm_add_sq_real]
    have e3 : ‖p - a‖ = ‖a - p‖ := norm_sub_rev _ _
    rw [e3]; ring
  -- F3: monotonicity of B
  have F3 : 0 ≤ ⟪B a - B p, a - p⟫_ℝ := by
    rw [real_inner_comm]; exact hBm a p
  have S1 : ⟪B b - B p, p - a⟫_ℝ = -⟪B a - B b, p - a⟫_ℝ - ⟪B a - B p, a - p⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]
    ring
  -- F4: Lipschitz bound
  have S2 : ⟪B b - B c, p - a⟫_ℝ = ⟪B b - B c, p - b⟫_ℝ + ⟪B b - B c, b - a⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  have F4 : ⟪B b - B c, b - a⟫_ℝ ≤ L₁ * ‖b - c‖ * ‖a - b‖ := by
    calc ⟪B b - B c, b - a⟫_ℝ ≤ ‖B b - B c‖ * ‖b - a‖ := real_inner_le_norm _ _
      _ ≤ L₁ * ‖b - c‖ * ‖a - b‖ := by
        rw [norm_sub_rev b a]
        exact mul_le_mul_of_nonneg_right (hBL b c) (norm_nonneg _)
  have F4' : 2 * (‖b - c‖ * ‖a - b‖) ≤ ‖b - c‖ ^ 2 + ‖a - b‖ ^ 2 := by
    nlinarith [sq_nonneg (‖b - c‖ - ‖a - b‖)]
  -- F5, F6: cocoercivity of C
  have S3 : ⟪C b - C p, p - a⟫_ℝ = -⟪C b - C p, b - p⟫_ℝ + ⟪C b - C p, b - a⟫_ℝ := by
    rw [← inner_neg_right, ← inner_add_right]; congr 1; abel
  have F5 := hC b p
  have F6 : ⟪C b - C p, b - a⟫_ℝ ≤ L₂⁻¹ * ‖C b - C p‖ ^ 2 + L₂ / 4 * ‖a - b‖ ^ 2 := by
    have h1 : ⟪C b - C p, b - a⟫_ℝ ≤ ‖C b - C p‖ * ‖a - b‖ := by
      rw [norm_sub_rev a b]; exact real_inner_le_norm _ _
    have h2 : ‖C b - C p‖ * ‖a - b‖ ≤ L₂⁻¹ * ‖C b - C p‖ ^ 2 + L₂ / 4 * ‖a - b‖ ^ 2 := by
      have key : 0 ≤ (‖C b - C p‖ - L₂ / 2 * ‖a - b‖) ^ 2 := sq_nonneg _
      have : L₂⁻¹ * ‖C b - C p‖ ^ 2 + L₂ / 4 * ‖a - b‖ ^ 2 - ‖C b - C p‖ * ‖a - b‖
          = L₂⁻¹ * (‖C b - C p‖ - L₂ / 2 * ‖a - b‖) ^ 2 := by
        field_simp; ring
      nlinarith [mul_nonneg (inv_nonneg.mpr hL₂.le) key]
    linarith
  have hab := sq_nonneg ‖a - b‖
  have hbc := sq_nonneg ‖b - c‖
  have hnn : 0 ≤ ‖b - c‖ * ‖a - b‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left F4 hlam0.le, mul_le_mul_of_nonneg_left F4' (mul_nonneg hlam0.le hL₁),
    mul_le_mul_of_nonneg_left F6 hlam0.le, mul_le_mul_of_nonneg_left F5 hlam0.le,
    mul_le_mul_of_nonneg_left F3 hlam0.le]
