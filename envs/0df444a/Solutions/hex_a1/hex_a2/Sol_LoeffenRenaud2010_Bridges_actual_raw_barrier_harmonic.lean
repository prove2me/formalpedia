-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_raw_barrier_harmonic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T13:48:12.595171+00:00
-- url     : https://prove2.me/submissions/291c79dd-9482-4911-8177-edb2cca43810

import Theorems.hex_35.hex_e6.Thm_LoeffenRenaud2010_Bridges_actual_generator_add_scaled
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Calculus.ContDiff.Operations

import Mathlib.Tactic.Linarith
open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W B : ℝ → ℝ)
    (hW1 : ContDiffOn ℝ 1 W (Ioi 0)) (hB2 : ContDiffOn ℝ 2 B (Ioi 0))
    (hW2 : X.σ ≠ 0 → ContDiffOn ℝ 2 W (Ioi 0))
    (hWi : ∀ x > 0, X.GeneratorIntegrable W x ∧ X.generator W x-q*W x=0)
    (hBi : ∀ x > 0, X.GeneratorIntegrable B x ∧ X.generator B x-q*B x=0) :
    ∀ c x, 0 < x →
      let g := fun t => B t+c*W t
      X.GeneratorIntegrable g x ∧ X.generator g x-q*g x=0 := by
  intro c x hx
  let g := fun t => B t+c*W t
  have hb : ContDiffAt ℝ 2 B x := (hB2 x hx).contDiffAt (Ioi_mem_nhds hx)
  have hw : ContDiffAt ℝ 1 W x := (hW1 x hx).contDiffAt (Ioi_mem_nhds hx)
  have hσ : X.σ=0 ∨ (ContDiffAt ℝ 2 B x ∧ ContDiffAt ℝ 2 W x) := by
    by_cases h : X.σ=0
    · exact Or.inl h
    · exact Or.inr ⟨hb,(hW2 h x hx).contDiffAt (Ioi_mem_nhds hx)⟩
  have h := LoeffenRenaud2010.Bridges.actual_generator_add_scaled X B W c x
    (hb.differentiableAt (by norm_num)) (hw.differentiableAt (by norm_num)) hσ (hBi x hx).1 (hWi x hx).1
  refine ⟨h.1,?_⟩
  change X.generator g x-q*g x=0
  rw [h.2]
  dsimp [g]
  nlinarith [(hBi x hx).2,(hWi x hx).2,mul_eq_zero_of_right c (hWi x hx).2]
