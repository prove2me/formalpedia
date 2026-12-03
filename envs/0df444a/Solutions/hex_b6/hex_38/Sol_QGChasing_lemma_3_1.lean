-- Prove2me | solution 1 for QGChasing.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:52:51.104798+00:00
-- url     : https://prove2.me/submissions/5ed8b70e-7d58-465f-b8b3-11dc3c1eff26

import Mathlib
import Definitions.hex_6c.hex_15.Def_HomotopyProxVM_IsSmoothParam

lemma qg_descent {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ)
    (hd : Differentiable ℝ g)
    (hG : ∀ x y, ‖gradient g x - gradient g y‖ ≤ L * ‖x - y‖)
    (x y : EuclideanSpace ℝ (Fin d)) :
    g y ≤ g x + inner ℝ (gradient g x) (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
  set G := gradient g
  have hg : ∀ x, HasGradientAt g (G x) x := fun x => (hd x).hasGradientAt
  set v := y - x
  let φ : ℝ → ℝ := fun t => g (x + t • v) - t * inner ℝ (G x) v - L / 2 * t ^ 2 * ‖v‖ ^ 2
  have hder : ∀ t, HasDerivAt φ
      (inner ℝ (G (x + t • v)) v - inner ℝ (G x) v - L * t * ‖v‖ ^ 2) t := by
    intro t
    have hl : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have h1 : HasDerivAt (fun s : ℝ => g (x + s • v)) (inner ℝ (G (x + t • v)) v) t := by
      have h' := (hg (x + t • v)).hasFDerivAt.comp_hasDerivAt t hl
      rw [InnerProductSpace.toDual_apply_apply] at h'
      exact h'
    have h2 : HasDerivAt (fun s : ℝ => s * inner ℝ (G x) v) (inner ℝ (G x) v) t := by
      simpa using (hasDerivAt_id t).mul_const (inner ℝ (G x) v)
    have h3 : HasDerivAt (fun s : ℝ => L / 2 * s ^ 2 * ‖v‖ ^ 2) (L * t * ‖v‖ ^ 2) t := by
      refine (((hasDerivAt_pow 2 t).const_mul (L / 2)).mul_const (‖v‖ ^ 2)).congr_deriv ?_
      push_cast; ring
    exact (h1.sub h2).sub h3
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t _ => (hder t).continuousAt.continuousWithinAt
    · exact fun t _ => (hder t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hder t).deriv]
      have hc : inner ℝ (G (x + t • v) - G x) v ≤ L * t * ‖v‖ ^ 2 := by
        calc inner ℝ (G (x + t • v) - G x) v ≤ ‖G (x + t • v) - G x‖ * ‖v‖ :=
              real_inner_le_norm _ _
          _ ≤ (L * ‖t • v‖) * ‖v‖ := by
              gcongr
              simpa using hG (x + t • v) x
          _ = L * t * ‖v‖ ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg (le_of_lt ht)]; ring
      rw [inner_sub_left] at hc
      linarith
  have := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp only [φ, zero_smul, add_zero, one_smul, one_mul, zero_mul, mul_zero, sub_zero,
    one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
  have hy : x + v = y := by simp [v]
  rw [hy] at this
  linarith

theorem solution {d : ℕ} (L : ℝ) (hL : 0 < L) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (hf : HomotopyProxVM.IsSmoothParam f L) (xs : EuclideanSpace ℝ (Fin d)) (hxs : ∀ z, f xs ≤ f z) (x : EuclideanSpace ℝ (Fin d)) :
    ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - f xs) := by
  obtain ⟨-, hd, hlip⟩ := hf
  set g := gradient f x
  have h := qg_descent f L hd hlip x (x - (1 / L) • g)
  have hv : x - (1 / L) • g - x = -((1 / L) • g) := by abel
  rw [hv, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    real_inner_self_eq_norm_sq, Real.norm_of_nonneg (by positivity)] at h
  have hmin := hxs (x - (1 / L) • g)
  have key : f xs ≤ f x - ‖g‖ ^ 2 / (2 * L) := by
    have : f x + -(1 / L * ‖g‖ ^ 2) + L / 2 * (1 / L * ‖g‖) ^ 2 = f x - ‖g‖ ^ 2 / (2 * L) := by
      field_simp; ring
    linarith
  have h2 : ‖g‖ ^ 2 / (2 * L) ≤ f x - f xs := by linarith
  rw [div_le_iff₀ (by positivity)] at h2
  linarith
