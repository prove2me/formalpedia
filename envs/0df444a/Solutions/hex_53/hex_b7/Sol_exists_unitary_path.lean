-- Prove2me | solution 1 for exists_unitary_path
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:12:10.182668+00:00
-- url     : https://prove2.me/submissions/7f913dd4-93e8-4256-bd92-108b9736cb0a

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_ad.hex_b9.Thm_exists_linear_ode_Icc
public import Theorems.hex_96.hex_16.Thm_unitary_of_linear_ode_Icc

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
theorem _root_.solution {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {A : ℝ → F →L[ℂ] F} {b : ℝ} (hb : 0 ≤ b) (hAc : ContinuousOn A (Icc 0 b))
    (hAs : ∀ t ∈ Icc 0 b, IsSelfAdjoint (A t)) :
    ∃ V : ℝ → F →L[ℂ] F, V 0 = 1 ∧ (∀ t ∈ Icc 0 b, V t ∈ unitary (F →L[ℂ] F)) ∧
      ∀ t ∈ Icc 0 b, HasDerivWithinAt V (I • (V t * A t)) (Icc 0 b) t := by
  set C : ℝ → F →L[ℂ] F := fun t => (-I) • A t with hCdef
  have hCc : ContinuousOn C (Icc 0 b) := by
    rw [hCdef]
    convert (hAc.const_smul (Complex.I)).neg using 1
    funext t
    simp
  obtain ⟨W, hW0, hW⟩ := exists_linear_ode_Icc hb hCc
  have hWd : ∀ t ∈ Icc 0 b, HasDerivWithinAt W (C t * W t) (Icc 0 b) t :=
    fun t ht => (hW t ht).hasDerivWithinAt
  have hskew : ∀ t ∈ Icc 0 b, star (C t) = -C t := by
    intro t ht
    have := (hAs t ht).star_eq
    simp [C, this]
  have hWu := unitary_of_linear_ode_Icc hCc hskew hW0 hWd
  refine ⟨fun t => star (W t), by simp [hW0], fun t ht => Unitary.star_mem (hWu t ht),
    fun t ht => ?_⟩
  have h := (hWd t ht).star
  refine (fun {f d₁ d₂ s x} (e : d₁ = d₂) (h : HasDerivWithinAt f d₂ s x) =>
    (by subst e; exact h : HasDerivWithinAt f d₁ s x)) ?_ h
  rw [star_mul, hskew t ht]
  simp only [C, neg_smul, neg_neg, mul_smul_comm]
