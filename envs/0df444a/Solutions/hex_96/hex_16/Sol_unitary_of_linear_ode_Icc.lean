-- Prove2me | solution 1 for unitary_of_linear_ode_Icc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:47:20.472974+00:00
-- url     : https://prove2.me/submissions/ff550659-5648-4917-8697-5cdf18fb279c

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_8d.hex_b2.Thm_eqOn_of_ode_Icc
public import Theorems.hex_58.hex_59.Thm_lipschitzWith_commutator

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Filter Topology intervalIntegral
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
variable [CompleteSpace 𝔸]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {C : ℝ → E →L[ℂ] E} {b : ℝ} (hC : ContinuousOn C (Icc 0 b))
    (hskew : ∀ t ∈ Icc 0 b, star (C t) = -C t) {W : ℝ → E →L[ℂ] E} (hW0 : W 0 = 1)
    (hW : ∀ t ∈ Icc 0 b, HasDerivWithinAt W (C t * W t) (Icc 0 b) t) :
    ∀ t ∈ Icc 0 b, W t ∈ unitary (E →L[ℂ] E) := by
  have hmem : ∀ t ∈ Ico 0 b, Icc 0 b ∈ 𝓝[Ici t] t := fun t ht =>
    mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1)
  have hWc : ContinuousOn W (Icc 0 b) := fun t ht => (hW t ht).continuousWithinAt
  -- `W* W = 1`
  have h1 : ∀ t ∈ Icc 0 b, star (W t) * W t = 1 := by
    have hcont : ContinuousOn (fun t => star (W t) * W t) (Icc 0 b) :=
      (continuous_star.comp_continuousOn hWc).mul hWc
    have hderiv : ∀ t ∈ Ico 0 b, HasDerivWithinAt (fun t => star (W t) * W t) 0 (Ici t) t := by
      intro t ht
      have ht' := Ico_subset_Icc_self ht
      have hd := ((hW t ht').star).mul (hW t ht')
      have h0 : star (C t * W t) * W t + star (W t) * (C t * W t) = 0 := by
        rw [star_mul, hskew t ht']
        simp only [mul_neg, neg_mul, mul_assoc]
        abel
      rw [h0] at hd
      exact hd.mono_of_mem_nhdsWithin (hmem t ht)
    intro t ht
    have := constant_of_has_deriv_right_zero hcont hderiv t ht
    rw [this, hW0, star_one, one_mul]
  -- `W W* = 1`
  have h2 : ∀ t ∈ Icc 0 b, W t * star (W t) = 1 := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := b)).exists_bound_of_continuousOn hC
    have hY : ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun t => W t * star (W t))
        (C t * (W t * star (W t)) - (W t * star (W t)) * C t) (Icc 0 b) t := by
      intro t ht
      have hd := (hW t ht).mul ((hW t ht).star)
      refine (fun {f d₁ d₂ s x} (e : d₁ = d₂) (h : HasDerivWithinAt f d₂ s x) =>
        (by subst e; exact h : HasDerivWithinAt f d₁ s x)) ?_ hd
      rw [star_mul, hskew t ht]
      simp only [mul_neg, mul_assoc]
      abel
    have hone : ∀ t ∈ Icc 0 b, HasDerivWithinAt (fun _ => (1 : E →L[ℂ] E))
        (C t * 1 - 1 * C t) (Icc 0 b) t := by
      intro t _
      rw [mul_one, one_mul, sub_self]
      exact hasDerivWithinAt_const _ _ _
    have := eqOn_of_ode_Icc (v := fun t Y => C t * Y - Y * C t)
      (fun t ht => lipschitzWith_commutator (hM t ht)) hY hone (by simp [hW0])
    exact fun t ht => this ht
  intro t ht
  exact Unitary.mem_iff.2 ⟨h1 t ht, h2 t ht⟩
