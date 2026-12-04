-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisDens.approx_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:07:55.429157+00:00
-- url     : https://prove2.me/submissions/f3fef4f2-b6e0-4dd7-a886-c7b9ba716b53

import Mathlib
import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_4e.hex_8a.Thm_GlobalTheory_Cont_CoeffAt_const_mul
import Theorems.hex_bc.hex_a4.Thm_GlobalTheory_Cont_ValueAt_const_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisDens
namespace GlobalTheory.CompanionTheory.EisDens
theorem _root_.solution {X : Type} [MeasurableSpace X] (m : ℕ → Measure X) (ν : Measure X)
    (f : X → ℂ) (b : X → ℝ) (c : ℝ) (hf : ∀ j, Integrable f (m j)) (hb : ∀ j, Integrable b (m j))
    (hbc : Tendsto (fun j => ∫ z, b z ∂m j) atTop (𝓝 c)) (hfν : Integrable f ν) (hbν : Integrable b ν)
    (happ : ∀ ε : ℝ, 0 < ε → ∃ f₁ : X → ℂ, (∀ j, Integrable f₁ (m j)) ∧ Integrable f₁ ν ∧
      Tendsto (fun j => ∫ z, f₁ z ∂m j) atTop (𝓝 (∫ z, f₁ z ∂ν)) ∧ ∀ z, ‖f z - f₁ z‖ ≤ ε * b z) :
    Tendsto (fun j => ∫ z, f z ∂m j) atTop (𝓝 (∫ z, f z ∂ν)) := by
  rw [Metric.tendsto_atTop]
  intro δ hδ
  set c' := ∫ z, b z ∂ν with hc'
  set B := |c| + |c'| + 1 with hBdef
  have hB : 0 < B := by positivity
  obtain ⟨f₁, h1, h2, h3, h4⟩ := happ (δ / (3 * B)) (by positivity)
  set ε := δ / (3 * B) with hεdef
  have hε : 0 < ε := by positivity
  have hεB : ε * B = δ / 3 := by
    rw [hεdef]; field_simp
  have hbd : ∀ μ : Measure X, Integrable f μ → Integrable f₁ μ → Integrable b μ →
      ‖∫ z, f z ∂μ - ∫ z, f₁ z ∂μ‖ ≤ ε * ∫ z, b z ∂μ := by
    intro μ a1 a2 a3
    rw [← integral_sub a1 a2, ← integral_const_mul]
    exact norm_integral_le_of_norm_le (a3.const_mul ε) (Eventually.of_forall h4)
  have ev1 : ∀ᶠ j in atTop, ∫ z, b z ∂m j < c + 1 := hbc.eventually_lt_const (lt_add_one c)
  have ev2 : ∀ᶠ j in atTop, dist (∫ z, f₁ z ∂m j) (∫ z, f₁ z ∂ν) < δ / 3 :=
    (Metric.tendsto_nhds.1 h3) _ (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (ev1.and ev2)
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨e1, e2⟩ := hN j hj
  have a1 := hbd (m j) (hf j) (h1 j) (hb j)
  have a2 := hbd ν hfν h2 hbν
  rw [dist_eq_norm] at e2 ⊢
  have tri : ‖∫ z, f z ∂m j - ∫ z, f z ∂ν‖ ≤ ‖∫ z, f z ∂m j - ∫ z, f₁ z ∂m j‖ +
      ‖∫ z, f₁ z ∂m j - ∫ z, f₁ z ∂ν‖ + ‖∫ z, f z ∂ν - ∫ z, f₁ z ∂ν‖ := by
    have e : ∫ z, f z ∂m j - ∫ z, f z ∂ν = (∫ z, f z ∂m j - ∫ z, f₁ z ∂m j) +
      (∫ z, f₁ z ∂m j - ∫ z, f₁ z ∂ν) - (∫ z, f z ∂ν - ∫ z, f₁ z ∂ν) := by ring
    rw [e]
    exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have b1 : ε * ∫ z, b z ∂m j ≤ ε * B := by
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    have := le_abs_self c
    have := abs_nonneg c'
    rw [hBdef]; linarith
  have b2 : ε * c' ≤ ε * B := by
    refine mul_le_mul_of_nonneg_left ?_ hε.le
    have := le_abs_self c'
    have := abs_nonneg c
    rw [hBdef]; linarith
  linarith
end GlobalTheory.CompanionTheory.EisDens
