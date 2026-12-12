-- Prove2me | solution 1 for HKOT23.FiniteSampler.finite_representation_walk
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:20:04.07311+00:00
-- url     : https://prove2.me/submissions/6e365268-a986-455c-b168-4a63c828bd32

import Mathlib
import Theorems.hex_d1.hex_a8.Thm_HKOT23_FiniteSampler_independent_walk_moment
import Theorems.hex_f1.hex_36.Thm_HKOT23_FiniteSampler_uniform_finite_measure_integral

set_option autoImplicit false
set_option linter.all false

open MeasureTheory
open scoped ENNReal BigOperators

theorem solution {J G R : Type*} [Fintype J] [Nonempty J] [Monoid G] [MeasurableSpace G]
    [MeasurableSingletonClass G] [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [Module ℚ≥0 R] [IsScalarTower ℚ≥0 ℝ R] [IsScalarTower ℚ≥0 R R] [SMulCommClass ℚ≥0 R R]
    (ρ : G →* R) (g : J → G) (L : ℕ) :
    let V (w : Fin L → J) := (List.ofFn (fun t => g (w t))).reverse.prod
    let μ := (Fintype.card (Fin L → J):ℝ≥0∞)⁻¹ • ∑ w : Fin L → J, Measure.dirac (V w)
    IsProbabilityMeasure μ ∧ ∫ U, ρ U ∂μ = ((Fintype.card J:ℝ)⁻¹ • ∑ j, ρ (g j))^L := by
  intro V μ
  have H := HKOT23.FiniteSampler.uniform_finite_measure_integral V ρ
  refine ⟨H.1,H.2.trans ?_⟩
  have hProd (w : Fin L → J) : ρ (V w) = (List.ofFn (fun t => ρ (g (w t)))).reverse.prod := by
    dsimp [V]
    rw [map_list_prod,List.map_reverse,List.map_ofFn]
    rfl
  simp_rw [hProd]
  have H := HKOT23.FiniteSampler.independent_walk_moment (ρ ∘ g) L
  simpa only [Finset.expect,Finset.card_univ,← NNRat.cast_smul_eq_nnqsmul ℝ,
    NNRat.cast_inv,NNRat.cast_natCast,Function.comp_apply] using H
