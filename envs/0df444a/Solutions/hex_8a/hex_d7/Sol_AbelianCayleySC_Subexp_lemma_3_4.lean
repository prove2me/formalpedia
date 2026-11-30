-- Prove2me | solution 1 for AbelianCayleySC.Subexp.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T15:56:18.67095+00:00
-- url     : https://prove2.me/submissions/fba187a0-a85c-4d52-a993-bcf66073852c

import Definitions.hex_e2.hex_6d.Def_AbelianCayleySC_Subexp_Cayley
import Definitions.hex_0c.hex_9c.Def_AbelianCayleySC_Subexp_RegularGraph
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring


open Finset
namespace AbelianCayleySC.Subexp

/-- **Lemma 3.4** (p.7). In `Cay(Γ, S)`, `√λ(χ + γ) ≤ √λ(χ) + √λ(γ)` for all characters
`χ, γ`; the paper's `χ + γ` is the pointwise product `χ * γ`. -/
theorem _root_.solution {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hS : IsSymmetricSet S) (χ γ : AddChar Γ ℂ) :
    Real.sqrt (charLam S (χ * γ)) ≤ Real.sqrt (charLam S χ) + Real.sqrt (charLam S γ) := by
  classical
  by_cases hS0 : S = ∅
  · norm_num [hS0, charLam, charAlpha]
  have hcard : 0 < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
  let den : ℝ := 2 * S.card
  have hden : 0 < den := by dsimp [den]; positivity
  let v (ψ : AddChar Γ ℂ) : EuclideanSpace ℂ ↥S :=
    WithLp.toLp 2 fun s => 1 - ψ s
  have hsquare (ψ : AddChar Γ ℂ) : ‖v ψ‖ ^ 2 = den * charLam S ψ := by
    have hα : (charAlpha S ψ).re = (∑ s ∈ S, (ψ s).re) / (S.card : ℝ) := by
      unfold charAlpha
      have hc : (1 / (S.card : ℂ)) = ((1 / (S.card : ℝ) : ℝ) : ℂ) := by
        simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
      rw [hc, Complex.mul_re]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
      rw [one_div, div_eq_mul_inv, mul_comm]
    have hunit (z : Γ) : ‖(1 : ℂ) - ψ z‖ ^ 2 = 2 - 2 * (ψ z).re := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one,
        Complex.normSq_eq_norm_sq (ψ z), ψ.norm_apply]
      simp [Complex.conj_re] <;> ring
    rw [PiLp.norm_sq_eq_of_L2]
    change (∑ s : ↥S, ‖(1 : ℂ) - ψ s‖ ^ 2) = _
    rw [Finset.sum_coe_sort S (fun z : Γ => ‖(1 : ℂ) - ψ z‖ ^ 2)]
    simp_rw [hunit]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [charLam, hα]
    dsimp [den]
    field_simp [hcard.ne'] <;> ring
  have hr (ψ : AddChar Γ ℂ) : ‖v ψ‖ = Real.sqrt den * Real.sqrt (charLam S ψ) := by
    have hnonneg : 0 ≤ charLam S ψ := by
      by_contra! h
      have hn := mul_neg_of_pos_of_neg hden h
      linarith only [hsquare ψ, sq_nonneg ‖v ψ‖, hn]
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [hsquare, mul_pow, Real.sq_sqrt hden.le, Real.sq_sqrt hnonneg]
  let u : EuclideanSpace ℂ ↥S := WithLp.toLp 2 fun s => χ s * (1 - γ s)
  have hu : ‖u‖ = ‖v γ‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [PiLp.norm_sq_eq_of_L2]
    change (∑ s : ↥S, ‖χ s * (1 - γ s)‖ ^ 2) = ∑ s : ↥S, ‖(1 : ℂ) - γ s‖ ^ 2
    simp only [norm_mul, χ.norm_apply, one_mul]
  have huv : v (χ * γ) = v χ + u := by
    apply PiLp.ext
    intro s
    change 1 - χ s * γ s = (1 - χ s) + χ s * (1 - γ s)
    ring
  have ht : ‖v (χ * γ)‖ ≤ ‖v χ‖ + ‖v γ‖ := by
    rw [huv, ← hu]
    exact norm_add_le _ _
  rw [hr, hr, hr, ← mul_add] at ht
  exact le_of_mul_le_mul_left ht (Real.sqrt_pos.2 hden)


end AbelianCayleySC.Subexp
