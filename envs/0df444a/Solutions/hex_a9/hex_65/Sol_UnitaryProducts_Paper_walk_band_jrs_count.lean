-- Prove2me | solution 1 for UnitaryProducts.Paper.walk_band_jrs_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:42:42.987434+00:00
-- url     : https://prove2.me/submissions/0e358919-e023-43b0-a43c-8cd7043630fd

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_9b.hex_c5.Def_UnitaryProducts_Walks_TrackedBandMultiplicity
public import Theorems.hex_24.hex_ac.Thm_UnitaryProducts_Paper_arcEigenvalueCount_evol
public import Theorems.hex_38.hex_14.Thm_UnitaryProducts_Paper_jrs_coefficient_tracked_band
public import Theorems.hex_e7.hex_3c.Thm_UnitaryProducts_Paper_walk_band_log
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution [NeZero d] (W : ℝ → 𝕄) (α β g : ℝ → ℝ) (ϑ : ℝ) (m : ℕ)
    (hW : (walk W 1).1) (hWc : ContinuousOn W (Icc (0 : ℝ) 1))
    (hband : trackedCircularBand W α β g) (hϑ : 0 < ϑ)
    (hϑg : ∀ s ∈ Icc (0 : ℝ) 1, ϑ ≤ g s) :
    ∃ a : ℝ → ℝ, spectrumAvoidsOpenArc W ϑ a ∧
      ∀ (Λ : ℝ → 𝕄) (hΛ : ∀ s ∈ Icc (0 : ℝ) 1, (Λ s).IsHermitian),
        (∀ s (hs : s ∈ Icc (0 : ℝ) 1), UnitaryProducts.evol (Λ s) 1 = W s ∧
          ∀ i, (hΛ s hs).eigenvalues i ∈ Icc (a s) (a s+(2*π-ϑ))) →
        ContDiffOn ℝ 2 Λ (Icc (0 : ℝ) 1) → 0 < m →
        (∀ s ∈ Icc (0 : ℝ) 1, arcEigenvalueCount (W s) (α s) (β s) = m) →
        (jrsCoefficientTracked Λ hΛ m g (fun s ↦ Icc (α s) (β s))).1 := by
  obtain ⟨a,hfree,h⟩ := walk_band_log W α β g ϑ hW hWc hband hϑ hϑg
  refine ⟨a,hfree,fun Λ hΛ hlog hC hm hcount ↦ ?_⟩
  have hB := h Λ hΛ hlog
  obtain ⟨hα,hβ,hg,hb⟩ := hband
  refine (jrs_coefficient_tracked_band Λ hΛ m g _).1.mpr
    ⟨hC,hg,fun s hs ↦ ⟨(hb s hs).1,(hB s hs).2.2.1⟩,hm,fun s hs ↦ ?_,α,β,hα,hβ,
      fun s hs ↦ ⟨rfl,(hb s hs).2.1.le,(hB s hs).1,(hB s hs).2.1⟩⟩
  rw [← hcount s hs, ← (hlog s hs).1, arcEigenvalueCount_evol (Λ s) (hΛ s hs)]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact (hB s hs).2.2.2 i
end UnitaryProducts.Paper
