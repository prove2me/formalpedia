-- Prove2me | solution 1 for CVStabilizer.finrank_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:29:40.959111+00:00
-- url     : https://prove2.me/submissions/70acfb63-39c2-442a-97d4-c7b9897de79c

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Definitions.hex_d7.hex_7e.Def_CVStabilizer_Weyl
open CVStabilizer

private theorem nondeg (n : ℕ) : (omega n).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro v hv
  apply Prod.ext
  · funext j
    have h := hv ((0, Pi.single j 1) : PhaseSpace n)
    simpa [omega_apply, Pi.single_apply, mul_ite] using h
  · funext j
    have h := hv ((Pi.single j 1, 0) : PhaseSpace n)
    simpa [omega_apply, Pi.single_apply, ite_mul] using h

private theorem orthoResult (n k : ℕ) (u : Fin k → PhaseSpace n)
    (hu : LinearIndependent ℝ u) (hiso : ∀ i j, omega n (u i) (u j) = 0) :
    let W := Submodule.span ℝ (Set.range u)
    let Wω := (omega n).orthogonal W
    k ≤ n ∧ W ≤ Wω ∧ Module.finrank ℝ Wω = 2 * n - k := by
  intro W Wω
  have inc : W ≤ Wω := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv => obtain ⟨j, rfl⟩ := hv; exact hiso j i
    | zero => simp
    | add _ _ _ _ ha hb => simp only [map_add, LinearMap.add_apply, ha, hb, zero_add]
    | smul r v _ h => simp only [map_smul, LinearMap.smul_apply, h, smul_zero]
  have dimW : Module.finrank ℝ W = k := by simpa [W] using finrank_span_eq_card hu
  have dimV : Module.finrank ℝ (PhaseSpace n) = 2 * n := by
    simp [PhaseSpace, Module.finrank_prod, two_mul]
  have dimO := LinearMap.BilinForm.finrank_orthogonal (nondeg n) W
  rw [dimV, dimW] at dimO
  change Module.finrank ℝ Wω = _ at dimO
  have him := Submodule.finrank_mono inc
  have hdim := Submodule.finrank_le W
  rw [dimW, dimV] at hdim
  rw [dimW, dimO] at him
  exact ⟨by omega, inc, dimO⟩

theorem solution (n k : ℕ) (u : Fin k → PhaseSpace n)
    (hu : LinearIndependent ℝ u) (hiso : ∀ i j, omega n (u i) (u j) = 0) :
    let W : Submodule ℝ (PhaseSpace n) := Submodule.span ℝ (Set.range u)
    let Wω : Submodule ℝ (PhaseSpace n) := (omega n).orthogonal W
    k ≤ n ∧ W ≤ Wω ∧ Module.finrank ℝ Wω = 2 * n - k := orthoResult n k u hu hiso
