-- Prove2me | solution 1 for RelaxedPRS.DRSSmooth.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-13T15:12:51.373574+00:00
-- url     : https://prove2.me/submissions/72c30508-142d-48b8-835c-2170ece72848

import Mathlib
import Definitions.hex_98.hex_41.Def_RelaxedPRS_DRSSmooth_Setting

open InnerProductSpace Filter
open scoped InnerProductSpace RealInnerProductSpace
open RelaxedPRS.DRSSmooth

set_option maxHeartbeats 1000000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Lemma B.1, p. 32; the printed `prox_{γf}(y)` is corrected to `prox_{γg}(y)`. -/
theorem solution (g : H → ℝ) (β : ℝ) (hβ : 0 < β)
    (hg : ThreeOpSplitting.ConvexRates.IsSmoothConvex β g)
    (γ : ℝ) (hγ : 0 < γ) (Pg : H → H)
    (hPg : ThreeOpSplitting.ConvexRates.IsProx γ (gE g) Pg) :
    ∀ x y : H,
      ‖gradient g (Pg x) - gradient g (Pg y)‖ ^ 2 ≤
        1 / (γ ^ 2 + β ^ 2) * ‖x - y‖ ^ 2 := by
  have hγne : γ ≠ 0 := ne_of_gt hγ
  -- Step 1: the proximal inequality, in `ℝ` rather than `EReal`.
  have hmin : ∀ x y : H,
      g (Pg x) + ‖Pg x - x‖ ^ 2 / (2 * γ) ≤ g y + ‖y - x‖ ^ 2 / (2 * γ) := by
    intro x y
    have h := hPg x y
    simp only [gE] at h
    rw [← EReal.coe_add, ← EReal.coe_add] at h
    exact EReal.coe_le_coe_iff.mp h
  -- Step 2: first-order condition at the proximal point.
  have hFOC : ∀ x : H, γ • gradient g (Pg x) = x - Pg x := by
    intro x
    have hminx : IsMinOn (fun y : H => g y + ‖y - x‖ ^ 2 / (2 * γ)) Set.univ (Pg x) := by
      intro y _
      simpa using hmin x y
    have hdir : ∀ v : H, HasLineDerivAt ℝ (fun y : H => g y + ‖y - x‖ ^ 2 / (2 * γ))
        ⟪gradient g (Pg x) + γ⁻¹ • (Pg x - x), v⟫ (Pg x) v := by
      intro v
      have h1 : HasLineDerivAt ℝ g (fderiv ℝ g (Pg x) v) (Pg x) v :=
        (hg.2.1 (Pg x)).hasFDerivAt.hasLineDerivAt v
      have hline : HasDerivAt (fun t : ℝ => Pg x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (Pg x)
      have h2 : HasLineDerivAt ℝ (fun y : H => ‖y - x‖ ^ 2) (2 * ⟪Pg x - x, v⟫) (Pg x) v := by
        have h3 := (hline.sub_const x).norm_sq
        simpa [HasLineDerivAt] using h3
      have h4 : HasLineDerivAt ℝ (fun y : H => ‖y - x‖ ^ 2 / (2 * γ))
          ((2 * ⟪Pg x - x, v⟫) / (2 * γ)) (Pg x) v :=
        HasDerivAt.div_const h2 (2 * γ)
      have hsum : HasLineDerivAt ℝ (fun y : H => g y + ‖y - x‖ ^ 2 / (2 * γ))
          (fderiv ℝ g (Pg x) v + (2 * ⟪Pg x - x, v⟫) / (2 * γ)) (Pg x) v := by
        have h := h1.add h4
        have hfun : ((fun t : ℝ => g (Pg x + t • v)) + fun t => ‖Pg x + t • v - x‖ ^ 2 / (2 * γ))
            = fun t : ℝ => g (Pg x + t • v) + ‖Pg x + t • v - x‖ ^ 2 / (2 * γ) := by
          funext t
          rfl
        rw [hfun] at h
        simpa only [HasLineDerivAt] using h
      have hval : ⟪gradient g (Pg x) + γ⁻¹ • (Pg x - x), v⟫
          = fderiv ℝ g (Pg x) v + (2 * ⟪Pg x - x, v⟫) / (2 * γ) := by
        rw [inner_add_left, real_inner_smul_left, inner_gradient_left]
        field_simp
      rw [hval]
      exact hsum
    have hz : ∀ v : H, ⟪gradient g (Pg x) + γ⁻¹ • (Pg x - x), v⟫ = 0 := by
      intro v
      exact hminx.hasLineDerivAt_eq_zero (hdir v) (by simp)
    have h0 : gradient g (Pg x) + γ⁻¹ • (Pg x - x) = 0 := by
      apply ext_inner_right ℝ
      intro v
      rw [hz v]
      simp
    have h1 : gradient g (Pg x) = -(γ⁻¹ • (Pg x - x)) := eq_neg_of_add_eq_zero_left h0
    have h2 : gradient g (Pg x) = γ⁻¹ • (x - Pg x) := by
      rw [h1, ← smul_neg, neg_sub]
    rw [h2, smul_smul, mul_inv_cancel₀ hγne, one_smul]
  -- Step 3: the gradient inequality for a convex differentiable function.
  have hgradineq : ∀ a b : H, g a + ⟪gradient g a, b - a⟫ ≤ g b := by
    intro a b
    have hconv : ConvexOn ℝ Set.univ (fun t : ℝ => g (a + t • (b - a))) := by
      refine ⟨convex_univ, ?_⟩
      intro s _ t _ α β hα hβ hsum
      have hβ' : β = 1 - α := by linarith
      subst hβ'
      have h := hg.1.2 (x := a + s • (b - a)) (Set.mem_univ _)
        (y := a + t • (b - a)) (Set.mem_univ _) hα (show (0 : ℝ) ≤ 1 - α by linarith) hsum
      simp only [smul_eq_mul]
      have harg : a + (α * s + (1 - α) * t) • (b - a)
          = α • (a + s • (b - a)) + (1 - α) • (a + t • (b - a)) := by
        module
      rw [harg]
      simpa [smul_eq_mul] using h
    have hderiv : HasDerivAt (fun t : ℝ => g (a + t • (b - a))) ⟪gradient g a, b - a⟫ 0 := by
      have h1 : HasLineDerivAt ℝ g (fderiv ℝ g a (b - a)) a (b - a) :=
        (hg.2.1 a).hasFDerivAt.hasLineDerivAt (b - a)
      simpa [HasLineDerivAt] using h1
    have hslope := hconv.le_slope_of_hasDerivAt (Set.mem_univ (0 : ℝ))
      (Set.mem_univ (1 : ℝ)) zero_lt_one hderiv
    have hslope1 : slope (fun t : ℝ => g (a + t • (b - a))) 0 1 = g b - g a := by
      rw [slope_def_field]
      simp [add_sub_cancel]
    rw [hslope1] at hslope
    linarith
  -- Step 4: monotonicity of the gradient.
  intro x y
  set p : H := Pg x with hp
  set q : H := Pg y with hq
  set u : H := gradient g p - gradient g q with hu
  have hx : x - p = γ • gradient g p := by
    rw [hp]
    exact (hFOC x).symm
  have hy : y - q = γ • gradient g q := by
    rw [hq]
    exact (hFOC y).symm
  have hx' : x = p + γ • gradient g p := by rw [← hx]; abel
  have hy' : y = q + γ • gradient g q := by rw [← hy]; abel
  have hmono : 0 ≤ ⟪u, p - q⟫ := by
    have h1 := hgradineq p q
    have h2 := hgradineq q p
    have h3 : ⟪gradient g p, q - p⟫ + ⟪gradient g q, p - q⟫ ≤ 0 := by linarith
    have h4 : ⟪gradient g p, q - p⟫ = -⟪gradient g p, p - q⟫ := by
      rw [← neg_sub p q, inner_neg_right]
    rw [h4] at h3
    have h5 : ⟪u, p - q⟫ = ⟪gradient g p, p - q⟫ - ⟪gradient g q, p - q⟫ := by
      rw [hu, inner_sub_left]
    rw [h5]
    linarith
  have hmono' : 0 ≤ ⟪p - q, u⟫ := by
    rwa [real_inner_comm (p - q) u] at hmono
  have hxy : x - y = (p - q) + γ • u := by
    rw [hx', hy', hu, smul_sub]
    abel
  have hnorm : ‖x - y‖ ^ 2 = ‖p - q‖ ^ 2 + 2 * γ * ⟪p - q, u⟫ + γ ^ 2 * ‖u‖ ^ 2 := by
    rw [hxy, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  have hsmooth : β * ‖u‖ ≤ ‖p - q‖ := by
    calc β * ‖u‖ = β * ‖gradient g p - gradient g q‖ := by rw [hu]
      _ ≤ β * (β⁻¹ * ‖p - q‖) :=
          mul_le_mul_of_nonneg_left (hg.2.2 p q) hβ.le
      _ = ‖p - q‖ := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hβ), one_mul]
  have hcross : 0 ≤ 2 * γ * ⟪p - q, u⟫ :=
    mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * γ) hmono'
  have hkey : (γ ^ 2 + β ^ 2) * ‖u‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hsq : (β * ‖u‖) ^ 2 ≤ ‖p - q‖ ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hβ.le (norm_nonneg u)) hsmooth 2
    nlinarith [hnorm, hsq, hcross]
  have hden : 0 < γ ^ 2 + β ^ 2 := by positivity
  have hfin : ‖u‖ ^ 2 ≤ 1 / (γ ^ 2 + β ^ 2) * ‖x - y‖ ^ 2 := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hden]
    nlinarith [hkey]
  simpa [hu, hp, hq] using hfin
