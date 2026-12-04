-- Prove2me | solution 1 for NonconvexSaddle.PGDVar.lemma_19
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:43:59.404939+00:00
-- url     : https://prove2.me/submissions/398f17f0-bfc8-48a8-b631-80b95d2b2dd9

import Mathlib
import Definitions.hex_ca.hex_27.Def_NonconvexSaddle_PGDVar_Setting

open scoped RealInnerProductSpace

open NonconvexSaddle.PGDVar in
theorem solution {d : ℕ} (f : NonconvexSaddle.PSGD.E d → ℝ) (ℓ ρ η : ℝ) (hℓ : 0 < ℓ) (hρ : 0 < ρ)
    (hA : NonconvexSaddle.PSGD.AssumptionA f ℓ ρ) (hη : 0 < η) (hηℓ : η ≤ 1 / ℓ) (x : NonconvexSaddle.PSGD.E d) :
    f (gdStep f η x) - f x ≤ -η * ‖gradient f x‖ ^ 2 / 2 := by
  obtain ⟨⟨hdiff, hlip⟩, -⟩ := hA
  set g := gradient f x with hg
  set v : NonconvexSaddle.PSGD.E d := -(η • g) with hv
  -- h(t) = f(x + t v) - t⟪g, v⟫ - ℓ t² ‖v‖² / 2 is antitone on [0, ∞)
  let h : ℝ → ℝ := fun t => f (x + t • v) - t * ⟪g, v⟫ - ℓ * t ^ 2 * ‖v‖ ^ 2 / 2
  have hderiv : ∀ t : ℝ, HasDerivAt h
      (⟪gradient f (x + t • v), v⟫ - ⟪g, v⟫ - ℓ * t * ‖v‖ ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h2 : HasFDerivAt f (fderiv ℝ f (x + t • v)) (x + t • v) :=
      (hdiff _).hasFDerivAt
    have h3 := h2.comp_hasDerivAt t h1
    have h4 : fderiv ℝ f (x + t • v) v = ⟪gradient f (x + t • v), v⟫ := by
      simp [gradient, InnerProductSpace.toDual_symm_apply]
    rw [h4] at h3
    have h5 : HasDerivAt (fun t : ℝ => t * ⟪g, v⟫) ⟪g, v⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g, v⟫
    have h6 : HasDerivAt (fun t : ℝ => ℓ * t ^ 2 * ‖v‖ ^ 2 / 2) (ℓ * t * ‖v‖ ^ 2) t := by
      have := (((hasDerivAt_pow 2 t).const_mul ℓ).mul_const (‖v‖ ^ 2)).div_const 2
      exact this.congr_deriv (by norm_num; ring)
    exact (h3.sub h5).sub h6
  have hanti : AntitoneOn h (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      have ht0 : 0 ≤ t := le_of_lt ht
      have hc : ⟪gradient f (x + t • v) - g, v⟫ ≤ ℓ * t * ‖v‖ ^ 2 := by
        calc ⟪gradient f (x + t • v) - g, v⟫ ≤ ‖gradient f (x + t • v) - g‖ * ‖v‖ :=
              real_inner_le_norm _ _
          _ ≤ ℓ * ‖(x + t • v) - x‖ * ‖v‖ :=
              mul_le_mul_of_nonneg_right (hlip _ _) (norm_nonneg _)
          _ = ℓ * t * ‖v‖ ^ 2 := by
              rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0]; ring
      rw [inner_sub_left] at hc
      linarith
  have key := hanti (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 zero_le_one) zero_le_one
  simp only [h, zero_smul, add_zero, zero_mul, one_smul, one_mul, one_pow] at key
  have hstep : gdStep f η x = x + v := by
    simp [gdStep, hv, hg, sub_eq_add_neg]
  rw [hstep]
  have hgv : ⟪g, v⟫ = -η * ‖g‖ ^ 2 := by
    rw [hv, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
  have hvn : ‖v‖ ^ 2 = η ^ 2 * ‖g‖ ^ 2 := by
    rw [hv, norm_neg, norm_smul, Real.norm_of_nonneg hη.le]; ring
  have hℓη : ℓ * η ≤ 1 := by rwa [le_div_iff₀ hℓ, mul_comm] at hηℓ
  have hg2 : 0 ≤ ‖g‖ ^ 2 := sq_nonneg _
  rw [hgv, hvn] at key
  nlinarith [mul_le_mul_of_nonneg_left hℓη (mul_nonneg hη.le hg2)]
