-- Prove2me | solution 1 for Mata2024.Bridges.occupationAffineBounded
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:09:49.739178+00:00
-- url     : https://prove2.me/submissions/6a5378bd-568d-4a11-80df-48d5e04ab957

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (α : ℝ) (hα : 0 < α) (Y Y' : ℝ≥0 → Ω → ℝ)
    (T T' : Ω → WithTop ℝ≥0) (f g : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : Measurable f) (hg : Measurable g)
    (hfC : ∀ y, ‖f y‖ ≤ C) (hgC : ∀ y, ‖g y‖ ≤ C)
    (hY : Measurable (fun p : Ω×ℝ => Y' p.2.toNNReal p.1))
    (hT : Measurable (fun ω => (T' ω : ℝ≥0∞)))
    (he : ∀ᵐ ω ∂P, (∀ t, Y t ω = Y' t ω) ∧ T ω=T' ω)
    (k l : ℝ)
    (hOcc : ∀ (u : ℝ → ℝ) (B : ℝ), 0 ≤ B → Measurable u → (∀ y, ‖u y‖ ≤ B) →
      let μ := P.prod (volume.restrict (Ici (0:ℝ)))
      let K (p : Ω×ℝ) :=
        if (p.2.toNNReal : WithTop ℝ≥0) < T' p.1 then
          Real.exp (-α*p.2)*u (Y' p.2.toNNReal p.1) else 0
      Measurable K ∧ Integrable K μ ∧ (∀ p, ‖K p‖ ≤ Real.exp (-α*p.2)*B) ∧
        occupation P α Y T u = ∫ p, K p ∂μ) :
    occupation P α Y T (fun y => k*f y+l*g y) =
      k*occupation P α Y T f+l*occupation P α Y T g := by
  let μ := P.prod (volume.restrict (Ici (0:ℝ)))
  let K (u : ℝ→ℝ) (p : Ω×ℝ) :=
    if (p.2.toNNReal : WithTop ℝ≥0) < T' p.1 then
      Real.exp (-α*p.2)*u (Y' p.2.toNNReal p.1) else 0
  have B : ∀ y, ‖k*f y+l*g y‖ ≤ ‖k‖*C+‖l‖*C := by
    intro y
    calc
      ‖k*f y+l*g y‖ ≤ ‖k*f y‖+‖l*g y‖ := norm_add_le _ _
      _ = ‖k‖*‖f y‖+‖l‖*‖g y‖ := by rw [norm_mul,norm_mul]
      _ ≤ ‖k‖*C+‖l‖*C := add_le_add
        (mul_le_mul_of_nonneg_left (hfC y) (norm_nonneg k))
        (mul_le_mul_of_nonneg_left (hgC y) (norm_nonneg l))
  obtain ⟨_,hiF,_,hF⟩ := hOcc f C hC hf hfC
  obtain ⟨_,hiG,_,hG⟩ := hOcc g C hC hg hgC
  have hB : 0 ≤ ‖k‖*C+‖l‖*C :=
    add_nonneg (mul_nonneg (norm_nonneg _) hC) (mul_nonneg (norm_nonneg _) hC)
  obtain ⟨_,_,_,hFG⟩ := hOcc (fun y => k*f y+l*g y) _ hB ((hf.const_mul k).add (hg.const_mul l)) B
  rw [hFG,hF,hG]
  change ∫ p, K (fun y => k*f y+l*g y) p ∂μ = _
  have E : ∀ p : Ω×ℝ, K (fun y => k*f y+l*g y) p = k*K f p+l*K g p := by
    intro p
    simp only [K]
    by_cases h : (p.2.toNNReal : WithTop ℝ≥0) < T' p.1 <;> simp only [h,if_true,if_false] <;> ring
  simp_rw [E]
  rw [integral_add (hiF.const_mul k) (hiG.const_mul l),integral_const_mul,integral_const_mul]
