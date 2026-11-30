-- Prove2me | solution 1 for norm_holW_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:58:48.618278+00:00
-- url     : https://prove2.me/submissions/6448d82a-fa11-4f44-85e5-0e6df40bd515

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_d3.hex_2d.Thm_star_coefAng
public import Theorems.hex_9e.hex_e4.Thm_holW_spec
public import Theorems.hex_73.hex_03.Thm_holW_mem_unitary
public import Theorems.hex_27.hex_56.Thm_circ_mem_ball

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (hG : DifferentiableOn ℂ G (ball 0 1)) {k₁ k₂ r s : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) (hs : s ∈ Ico (0 : ℝ) 1) {ε : ℝ}
    (hε : ∀ θ ∈ Icc 0 (2 * π), ‖coefAng G k₂ s θ - coefAng G k₁ r θ‖ ≤ ε)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) :
    ‖holW G k₂ s θ - holW G k₁ r θ‖ ≤ ε * θ := by
  letI : ContinuousSMul ℝ (L2N →L[ℂ] L2N) := ⟨by
    have hsmul : (fun p : ℝ × (L2N →L[ℂ] L2N) => p.1 • p.2) =
        fun p => ((p.1 : ℂ) • p.2) := by
      funext p
      exact RCLike.real_smul_eq_coe_smul (K := ℂ) p.1 p.2
    rw [hsmul]
    fun_prop⟩
  letI : StarModule ℝ (L2N →L[ℂ] L2N) :=
    ⟨fun a T => by
      change star ((a : ℂ) • T) = (a : ℂ) • star T
      rw [star_smul]
      simp⟩
  obtain ⟨hr0, hrd⟩ := holW_spec k₁ isOpen_ball hG (circ_mem_ball hr)
  obtain ⟨hs0, hsd⟩ := holW_spec k₂ isOpen_ball hG (circ_mem_ball hs)
  have hru : ∀ t ∈ Icc 0 (2 * π), holW G k₁ r t ∈ unitary (L2N →L[ℂ] L2N) := fun t ht =>
    holW_mem_unitary k₁ isOpen_ball hG (circ_mem_ball hr) ht
  have hsu : ∀ t ∈ Icc 0 (2 * π), holW G k₂ s t ∈ unitary (L2N →L[ℂ] L2N) := fun t ht =>
    holW_mem_unitary k₂ isOpen_ball hG (circ_mem_ball hs) ht
  set g : ℝ → L2N →L[ℂ] L2N := fun t => star (holW G k₁ r t) * holW G k₂ s t with hg
  have hgd : ∀ t ∈ Icc 0 (2 * π), HasDerivWithinAt g
      (star (holW G k₁ r t) * (coefAng G k₂ s t - coefAng G k₁ r t) * holW G k₂ s t)
      (Icc 0 (2 * π)) t := by
    intro t ht
    have hst : HasDerivWithinAt (fun t => star (holW G k₁ r t))
        (star (coefAng G k₁ r t * holW G k₁ r t)) (Icc 0 (2 * π)) t :=
      (starL' ℝ (A := L2N →L[ℂ] L2N)).hasFDerivAt.comp_hasDerivWithinAt t (hrd t ht)
    have hd := hst.mul (hsd t ht)
    refine (fun {f d₁ d₂ s x} (e : d₁ = d₂) (h : HasDerivWithinAt f d₂ s x) =>
      (by subst e; exact h : HasDerivWithinAt f d₁ s x)) ?_ hd
    rw [star_mul, star_coefAng]
    noncomm_ring
  have hbound : ∀ t ∈ Ico 0 (2 * π),
      ‖star (holW G k₁ r t) * (coefAng G k₂ s t - coefAng G k₁ r t) * holW G k₂ s t‖ ≤ ε := by
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    rw [CStarRing.norm_mul_mem_unitary _ (hsu t ht'),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hru t ht'))]
    exact hε t ht'
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' hgd hbound θ hθ
  have hg0 : g 0 = 1 := by simp [hg, hr0, hs0]
  rw [hg0, sub_zero] at hmv
  have heq : holW G k₂ s θ - holW G k₁ r θ = holW G k₁ r θ * (g θ - 1) := by
    simp only [hg, mul_sub, mul_one, ← mul_assoc, Unitary.mul_star_self_of_mem (hru θ hθ),
      one_mul]
  rw [heq, CStarRing.norm_mem_unitary_mul _ (hru θ hθ)]
  exact hmv
