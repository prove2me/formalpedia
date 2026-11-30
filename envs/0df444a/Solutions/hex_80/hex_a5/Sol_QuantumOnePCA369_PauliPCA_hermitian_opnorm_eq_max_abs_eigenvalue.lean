-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.hermitian_opnorm_eq_max_abs_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:03:48.565542+00:00
-- url     : https://prove2.me/submissions/6381ee09-d79a-49b0-9eb3-d31c6b977452

import Mathlib
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.ONaux
variable {n : Type} [Fintype n] [DecidableEq n]
lemma eig0_mem (A : Matrix n n ℂ) (hA : A.IsHermitian) (i : Fin (Fintype.card n)) :
    hA.eigenvalues₀ i ∈ spectrum ℝ A := by
  set e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have h := hA.eigenvalues_mem_spectrum_real (e i)
  have : hA.eigenvalues (e i) = hA.eigenvalues₀ i := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  rwa [this] at h
theorem opnorm_eigen [Nonempty n] (A : Matrix n n ℂ) (hA : A.IsHermitian) :
    (∀ i, |hA.eigenvalues₀ i| ≤ ‖A‖) ∧ ∃ i, ‖A‖ = |hA.eigenvalues₀ i| := by
  constructor
  · intro i
    have hr := eig0_mem A hA i
    have hc : (algebraMap ℝ ℂ (hA.eigenvalues₀ i)) ∈ spectrum ℂ A :=
      (spectrum.algebraMap_mem_iff ℂ).2 hr
    have := spectrum.norm_le_norm_of_mem hc
    simpa [Complex.norm_real, Real.norm_eq_abs] using this
  · have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
    obtain ⟨z, hz, hzr⟩ := spectrum.exists_nnnorm_eq_spectralRadius A
    rw [hsa.spectralRadius_eq_nnnorm] at hzr
    have hzn : ‖z‖ = ‖A‖ := by
      have := congrArg ENNReal.toReal hzr
      simpa using this
    have hzre : z = (z.re : ℂ) := hsa.mem_spectrum_eq_re hz
    have hr : z.re ∈ spectrum ℝ A := by
      rw [← spectrum.algebraMap_mem_iff ℂ]; simpa [← hzre] using hz
    rw [hA.spectrum_real_eq_range_eigenvalues] at hr
    obtain ⟨j, hj⟩ := hr
    set e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
    refine ⟨e.symm j, ?_⟩
    have : hA.eigenvalues₀ (e.symm j) = z.re := by
      rw [← hj]; simp [Matrix.IsHermitian.eigenvalues, e]
    rw [this, ← hzn, hzre]; simp
theorem opnorm_psd [Nonempty n] (A : Matrix n n ℂ) (hpsd : A.PosSemidef)
    (h0 : 0 < Fintype.card n) : ‖A‖ = hpsd.isHermitian.eigenvalues₀ ⟨0, h0⟩ := by
  have hA := hpsd.isHermitian
  obtain ⟨hle, i, hi⟩ := opnorm_eigen A hA
  have hnn : ∀ j, 0 ≤ hA.eigenvalues₀ j := by
    intro j
    have h := hpsd.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) j)
    simpa [Matrix.IsHermitian.eigenvalues] using h
  have hmono : hA.eigenvalues₀ i ≤ hA.eigenvalues₀ ⟨0, h0⟩ :=
    hA.eigenvalues₀_antitone (Fin.le_def.2 (Nat.zero_le _))
  apply le_antisymm
  · rw [hi, abs_of_nonneg (hnn i)]; exact hmono
  · have := hle ⟨0, h0⟩
    rwa [abs_of_nonneg (hnn _)] at this
end QuantumOnePCA369.PauliPCA.ONaux
open Matrix in
open scoped Matrix.Norms.L2Operator in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix n n ℂ) (hA : A.IsHermitian), (∀ i, |hA.eigenvalues₀ i| ≤ ‖A‖) ∧ ∃ i, ‖A‖ = |hA.eigenvalues₀ i| := by
  intro n _ _ _ A hA
  exact QuantumOnePCA369.PauliPCA.ONaux.opnorm_eigen A hA
