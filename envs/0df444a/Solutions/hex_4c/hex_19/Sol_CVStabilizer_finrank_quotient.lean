-- Prove2me | solution 1 for CVStabilizer.finrank_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Anders Rodem
-- created : 2026-11-29T14:29:41.879862+00:00
-- url     : https://prove2.me/submissions/57574c71-bd4b-4ca2-b238-664a017e3a93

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
    Module.finrank ℝ (Wω ⧸ W.comap Wω.subtype) = 2 * (n - k) := by
  intro W Wω
  obtain ⟨hk, inc, dimO⟩ := orthoResult n k u hu hiso
  change W ≤ Wω at inc
  change Module.finrank ℝ Wω = _ at dimO
  have dimW : Module.finrank ℝ W = k := by simpa [W] using finrank_span_eq_card hu
  have dimC : Module.finrank ℝ (W.comap Wω.subtype) = k := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.map_comap_subtype, inf_eq_right.mpr inc, dimW]
  have dimQ := (W.comap Wω.subtype).finrank_quotient_add_finrank
  rw [dimC, dimO] at dimQ
  omega
