-- Prove2me | solution 1 for NesterovRCD.Sublinear.block_descent
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:39:36.126464+00:00
-- url     : https://prove2.me/submissions/4b4602a9-5f8b-4e84-a82d-94bce6e807f4

import Mathlib
import Definitions.hex_28.hex_e0.Def_NesterovRCD_Sublinear_Basic

/-!
Block descent lemma (Nesterov, CORE DP 2010/2, (2.3)).

Along the segment `t ↦ x + t • U_i h` put
`φ t = f (x + t • U_i h) - t * ⟨f'_i(x), h⟩ - L_i / 2 * ‖h‖ ^ 2 * t ^ 2`.
The chain rule gives `φ' t = ⟨f'_i(x + U_i (t • h)) - f'_i(x), h⟩ - L_i * t * ‖h‖ ^ 2`, and the
coordinate-wise Lipschitz condition (2.2) bounds the first term by `L_i * t * ‖h‖ ^ 2` for
`t ≥ 0`.  Hence `φ` is antitone on `[0, 1]`, and `φ 1 ≤ φ 0` is the claim.
-/

open NesterovRCD.Sublinear

variable {n : ℕ} {E : Fin n → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

theorem solution (f : Blocks E → ℝ) (L : Fin n → ℝ) (hL : CoordLipschitz f L)
    (x : Blocks E) (i : Fin n) (h : E i) :
    f (x + Pi.single i h) ≤ f x + partialGrad f x i h + L i / 2 * ‖h‖ ^ 2 := by
  obtain ⟨hdiff, -, hlip⟩ := hL
  -- the partial gradient is the full derivative applied to the embedded block vector `U_i h`
  have hpg : ∀ y : Blocks E, partialGrad f y i h = fderiv ℝ f y (Pi.single i h) := fun _ => rfl
  -- `t • U_i h = U_i (t • h)`
  have hsingle : ∀ t : ℝ, t • (Pi.single i h : Blocks E) = Pi.single i (t • h) :=
    fun t => (Pi.single_smul i t h).symm
  -- chain rule: derivative of the restriction of `f` to the line `t ↦ x + t • U_i h`
  have hg : ∀ t : ℝ, HasDerivAt (fun s : ℝ => f (x + s • (Pi.single i h : Blocks E)))
      (partialGrad f (x + Pi.single i (t • h)) i h) t := by
    intro t
    have hline : HasDerivAt (fun s : ℝ => x + s • (Pi.single i h : Blocks E))
        (Pi.single i h) t := by
      simpa using ((hasDerivAt_id t).smul_const (Pi.single i h : Blocks E)).const_add x
    have hcomp :=
      (hdiff (x + t • (Pi.single i h : Blocks E))).hasFDerivAt.comp_hasDerivAt t hline
    rw [hpg, ← hsingle]
    exact hcomp
  -- the Lipschitz condition (2.2) along the line, for `t ≥ 0`
  have hbound : ∀ t : ℝ, 0 ≤ t →
      partialGrad f (x + Pi.single i (t • h)) i h - partialGrad f x i h ≤ L i * t * ‖h‖ ^ 2 := by
    intro t ht
    calc partialGrad f (x + Pi.single i (t • h)) i h - partialGrad f x i h
        = (partialGrad f (x + Pi.single i (t • h)) i - partialGrad f x i) h := rfl
      _ ≤ ‖(partialGrad f (x + Pi.single i (t • h)) i - partialGrad f x i) h‖ :=
          Real.le_norm_self _
      _ ≤ ‖partialGrad f (x + Pi.single i (t • h)) i - partialGrad f x i‖ * ‖h‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (L i * ‖t • h‖) * ‖h‖ :=
          mul_le_mul_of_nonneg_right (hlip i x (t • h)) (norm_nonneg h)
      _ = L i * t * ‖h‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht]; ring
  -- the auxiliary function and its derivative
  let φ : ℝ → ℝ := fun t =>
    f (x + t • (Pi.single i h : Blocks E)) - t * partialGrad f x i h - L i / 2 * ‖h‖ ^ 2 * t ^ 2
  have hφ : ∀ t : ℝ, HasDerivAt φ
      (partialGrad f (x + Pi.single i (t • h)) i h - partialGrad f x i h - L i * t * ‖h‖ ^ 2)
      t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => s * partialGrad f x i h) (partialGrad f x i h) t := by
      simpa using (hasDerivAt_id t).mul_const (partialGrad f x i h)
    have h3 : HasDerivAt (fun s : ℝ => L i / 2 * ‖h‖ ^ 2 * s ^ 2) (L i * t * ‖h‖ ^ 2) t := by
      have h4 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have h5 : L i / 2 * ‖h‖ ^ 2 * (2 * t) = L i * t * ‖h‖ ^ 2 := by ring
      exact (h4.const_mul (L i / 2 * ‖h‖ ^ 2)).congr_deriv h5
    exact ((hg t).sub h2).sub h3
  -- `φ' ≤ 0` on `(0, 1)`, so `φ` is antitone on `[0, 1]`
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact fun t _ => (hφ t).continuousAt.continuousWithinAt
    · exact fun t _ => (hφ t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hφ t).deriv]
      linarith [hbound t ht.1.le]
  have h01 : φ 1 ≤ φ 0 :=
    hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have e1 : φ 1 = f (x + Pi.single i h) - partialGrad f x i h - L i / 2 * ‖h‖ ^ 2 := by
    simp only [φ, one_smul, one_mul, one_pow, mul_one]
  have e0 : φ 0 = f x := by
    simp only [φ, zero_smul, add_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero]
  rw [e1, e0] at h01
  linarith
