-- Prove2me | solution 1 for UnitaryProducts.Paper.width_band_gap_incomparable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T18:28:44.190695+00:00
-- url     : https://prove2.me/submissions/ecc515fc-7a89-4500-911a-7ce7751bf9ba

module
public import Definitions.hex_15.hex_65.Def_UnitaryProducts_Spectral_SampledWidth
public import Definitions.hex_d4.hex_e6.Def_UnitaryProducts_Spectral_BandTransfer
public import Definitions.hex_86.hex_f2.Def_UnitaryProducts_Spectral_WidthAndGap
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Set Matrix
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
namespace UnitaryProducts.Paper
theorem _root_.solution :
    (∀ (d : ℕ) (h : Matrix (Fin d) (Fin d) ℂ) (hh : h.IsHermitian), h = 0 →
      (∀ w : ℝ, 0 ≤ w → ∀ p q, |hh.eigenvalues p - hh.eigenvalues q| ≤ w) ∧
      ∀ (S : Finset (Fin d)) (hS : S.Nonempty) (hR : Sᶜ.Nonempty),
        finiteEigenphaseGap hh.eigenvalues S hS hR = 0) ∧
    (∃ (hh : (diagonal ![(0:ℂ), 7]).IsHermitian),
      (∀ w : ℝ, w < 2*π → ∃ p q, w < |hh.eigenvalues p - hh.eigenvalues q|) ∧
      ∃ (S : Finset (Fin 2)) (hS : S.Nonempty) (hR : Sᶜ.Nonempty),
        0 < finiteEigenphaseGap hh.eigenvalues S hS hR) := by
  refine ⟨fun d h hh h0 ↦ ?_, ?_⟩
  -- (i) Every eigenvalue of the zero sample is `0`: each width bound holds, and every circular
  -- distance between eigenphases is `‖0‖ = 0`.
  · have hz : hh.eigenvalues = 0 := hh.eigenvalues_eq_zero_iff.mpr h0
    exact ⟨fun w hw p q ↦ by simp [hz, hw], fun S hS hR ↦ by simp only [finiteEigenphaseGap, hz,
      Pi.zero_apply, sub_self, AddCircle.coe_zero, norm_zero, Finset.inf'_const]⟩
  -- (ii) The sample `diag(0,7)`.
  · have hsa : IsSelfAdjoint ![(0:ℂ), 7] := by
      -- Finite case analysis over the two entries of `![0, 7]`: both `0` and `7` are real.
      ext i; fin_cases i <;> simp
    let hh := isHermitian_diagonal_of_self_adjoint _ hsa
    -- Its eigenvalues are `0` (at index `p`) and `7` (at index `q`).
    have hmem (r : ℝ) (hr : (r:ℂ) ∈ Set.range ![(0:ℂ), 7]) : ∃ p, hh.eigenvalues p = r := by
      have hc : (algebraMap ℝ ℂ r) ∈ spectrum ℂ (diagonal ![(0:ℂ), 7]) := by
        rw [spectrum_diagonal]; exact hr
      have hR := (spectrum.algebraMap_mem_iff ℂ).mp hc
      rwa [hh.spectrum_real_eq_range_eigenvalues] at hR
    obtain ⟨p, hp⟩ := hmem 0 ⟨0, by simp⟩
    obtain ⟨q, hq⟩ := hmem 7 ⟨1, by simp⟩
    have hpq : p ≠ q := fun h ↦ by rw [h, hq] at hp; norm_num at hp
    -- Width: `7 > 2π`, so the difference `7 - 0` exceeds every width `w < 2π`.
    have h2pi : 2*π < 7 := by linarith [Real.pi_lt_d2]
    refine ⟨hh, fun w hw ↦ ⟨q, p, ?_⟩, {p}, Finset.singleton_nonempty p,
      ⟨q, by simpa [eq_comm] using hpq⟩, ?_⟩
    · rw [hp, hq]; norm_num; linarith
    -- Gap of the band `{p}`: its complement is `{q}`, and `0 - 7 ∉ 2πℤ` because
    -- `2π < 7 < 4π`, so the eigenphase gap is a positive norm on the circle.
    · have hq' : ∀ j ∈ ({p} : Finset (Fin 2))ᶜ, j = q := fun j hj ↦
        (show ∀ j p q : Fin 2, j ≠ p → p ≠ q → j = q by decide) j p q (by simpa using hj) hpq
      have hne : ((hh.eigenvalues p - hh.eigenvalues q : ℝ) : AddCircle (2*π)) ≠ 0 := by
        rw [hp, hq, Ne, AddCircle.coe_eq_zero_iff]
        rintro ⟨n, hn⟩
        have hn' : (n:ℝ)*(2*π) = -7 := by simpa [zsmul_eq_mul] using hn
        rcases le_or_gt n (-2) with h | h
        · have hr : (n:ℝ) ≤ -2 := by exact_mod_cast h
          linarith [Real.pi_gt_three, mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ 2*π)]
        · have hr : (-1:ℝ) ≤ n := by exact_mod_cast h
          linarith [Real.pi_gt_three, mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ 2*π)]
      unfold finiteEigenphaseGap
      refine (Finset.lt_inf'_iff _).mpr fun i hi ↦ ?_
      rw [Finset.mem_singleton] at hi
      subst hi
      refine (Finset.lt_inf'_iff _).mpr fun j hj ↦ ?_
      rw [hq' j hj]
      exact norm_pos_iff.mpr hne
end UnitaryProducts.Paper
