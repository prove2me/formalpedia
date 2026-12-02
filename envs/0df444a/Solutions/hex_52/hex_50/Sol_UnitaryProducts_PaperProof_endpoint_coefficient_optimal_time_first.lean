-- Prove2me | solution 1 for UnitaryProducts.PaperProof.endpoint_coefficient_optimal_time_first
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:24:44.881005+00:00
-- url     : https://prove2.me/submissions/ceaf0f83-4d60-472b-9eaf-19f874874874

module
public import Definitions.hex_83.hex_e4.Def_UnitaryProducts_PaperProof_ExamplesPi
public import Definitions.hex_7b.hex_fe.Def_UnitaryProducts_PaperProof_OddResonance
public import Theorems.hex_7f.hex_ea.Thm_UnitaryProducts_PaperProof_odd_resonant_runtimes
public import Theorems.hex_21.hex_ab.Thm_UnitaryProducts_PaperProof_endpoint_coefficient_le_of_odd_resonances
public import Theorems.hex_cd.hex_73.Thm_UnitaryProducts_PaperProof_linear_coefficient_le_of_quadratic_error
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Set Filter
open scoped Topology
open UnitaryProducts UnitaryProducts.PaperProof
namespace UnitaryProducts.PaperProof
theorem _root_.solution
    {E A : ℝ → ℕ → ℝ → ℝ} {w c : ℝ}
    (hw : 0 < w) (hw2 : w < 2 * π)
    (haxis : ∀ ω : ℝ, 0 < ω → ω < w → ∀ θ : ℝ,
      Tendsto (fun T : ℕ ↦ A ω T θ) atTop
        (𝓝 (|θ| * (1 / (2 * Real.sin (ω / 2)) - 1 / ω))))
    (herror : ∀ ω : ℝ, 0 < ω → ω < w →
      ∃ C : ℝ, ∀ᶠ θ in 𝓝[≠] (0 : ℝ), ∀ T m : ℕ, 0 < T →
        (T : ℝ) * ω = (2 * m + 1) * π →
        |E ω T θ - A ω T θ| ≤ C * θ ^ 2)
    (hcomparison : ∀ ω : ℝ, 0 < ω → ω < w →
      ∃ K : ℝ, ∀ᶠ θ in 𝓝[≠] (0 : ℝ), ∀ T m : ℕ, 0 < T →
        (T : ℝ) * ω = (2 * m + 1) * π →
        E ω T θ ≤ c * ω * |θ| + K * θ ^ 2) :
    1 / (2 * w * Real.sin (w / 2)) - 1 / w ^ 2 ≤ c := by
  apply endpoint_coefficient_le_of_odd_resonances hw hw2
  intro ω q m hω hωw hq hres
  obtain ⟨C, hC⟩ := herror ω hω hωw
  obtain ⟨K, hK⟩ := hcomparison ω hω hωw
  have hruntimes := odd_resonant_runtimes hq hres
  let a := 1 / (2 * ω * Real.sin (ω / 2)) - 1 / ω ^ 2
  have hsin : Real.sin (ω / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity : 0 < ω / 2)
      (by linarith)).ne'
  have hfactor (θ : ℝ) :
      |θ| * (1 / (2 * Real.sin (ω / 2)) - 1 / ω) = a * (ω * |θ|) := by
    dsimp only [a]
    field_simp
  have hfirst : ∀ᶠ θ in 𝓝[≠] (0 : ℝ),
      a * (ω * |θ|) ≤ c * ω * |θ| + (K + C) * θ ^ 2 := by
    filter_upwards [hC, hK] with θ hCθ hKθ
    have hlim := (haxis ω hω hωw θ).comp hruntimes.2
    rw [hfactor θ] at hlim
    apply le_of_tendsto hlim
    apply Eventually.of_forall
    intro k
    have hT := (hruntimes.1 k).1
    have hodd := (hruntimes.1 k).2
    have he := (abs_le.mp (hCθ _ _ hT hodd)).1
    have hc := hKθ _ _ hT hodd
    change A ω (q * (2 * k + 1)) θ ≤ _
    rw [add_mul]
    linarith only [he, hc]
  have hnormalized : Tendsto (fun θ : ℝ ↦ a * (ω * |θ|) / (ω * |θ|))
      (𝓝[≠] 0) (𝓝 a) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with θ hθ
    have hθne : θ ≠ 0 := hθ
    have hn : ω * |θ| ≠ 0 := mul_ne_zero hω.ne' (abs_ne_zero.mpr hθne)
    simp only [mul_div_cancel_right₀ _ hn]
  exact linear_coefficient_le_of_quadratic_error hω hnormalized hfirst
end UnitaryProducts.PaperProof
