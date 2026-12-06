-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePrimes.regAt_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:36:22.214044+00:00
-- url     : https://prove2.me/submissions/72924809-da6f-42ec-b679-735fc2f6c9e5

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Theorems.hex_ea.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_adjoin_eq
import Theorems.hex_99.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_aeval_eq_dh_mul
import Theorems.hex_e0.hex_21.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_dh_cMon
import Theorems.hex_32.hex_a8.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_dh_mem
import Theorems.hex_d0.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_exists_form_dh
import Theorems.hex_87.hex_d3.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_cMon
import Theorems.hex_9f.hex_5d.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_homog_mul
import Theorems.hex_37.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_TiePrimes_mem_Wp_iff
import Theorems.hex_f5.hex_5a.Thm_GlobalTheory_T_regAt_iff_chart_localization
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
section Chart
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
omit [∀ k, Fintype (J k)]
end Chart
end GlobalTheory.CompanionTheory.Ar.TiePrimes
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePrimes
open MvPolynomial
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
variable {Sc : Scheme.{0}} {ξ : Spec (CommRingCat.of Ω) ⟶ Sc} {y : (Σ k, J k) → Ω}
variable (tie : CoordTie ℤ ξ (seg y))
theorem solution (p : Cpt ξ) (a : Ω) :
    a ∈ regAt ξ p ↔ ∃ (d : K → ℕ) (g h : MRing J), IsMultiHomog g d ∧ IsMultiHomog h d ∧
      h ∉ Wp tie p ∧ aeval y g = a * aeval y h := by
  obtain ⟨c, hp⟩ := tie.cover p
  have hc := ne_of_seg hp.1
  have h0 : ∀ d : K → ℕ, (∏ k, y ⟨k, c k⟩ ^ d k) ≠ 0 := fun d =>
    Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ (hc k)
  constructor
  · intro ha
    obtain ⟨s, hs, hu, hsa⟩ := (GlobalTheory.T.regAt_iff_chart_localization Sc Ω ξ ℤ _ (seg y) tie c p hp a).1 ha
    rw [adjoin_eq hc] at hs hsa
    obtain ⟨f₁, rfl⟩ := hs
    obtain ⟨f₂, e₂⟩ := hsa
    obtain ⟨D₁, F₁, hF₁, e₁⟩ := exists_form_dh hc f₁
    obtain ⟨D₂, F₂, hF₂, e₃⟩ := exists_form_dh hc f₂
    change dh y c f₂ = _ at e₂
    change unitAt ξ p (dh y c f₁) at hu
    have hg : IsMultiHomog (F₂ * cMon c D₁) (D₁ + D₂) := by
      have := homog_mul hF₂ (homog_cMon c D₁)
      rwa [add_comm] at this
    have hh : IsMultiHomog (F₁ * cMon c D₂) (D₁ + D₂) := homog_mul hF₁ (homog_cMon c D₂)
    have d₁ : dh y c (F₁ * cMon c D₂) = dh y c f₁ := by rw [map_mul, dh_cMon y c hc, _root_.mul_one, e₁]
    have d₂ : dh y c (F₂ * cMon c D₁) = dh y c f₁ * a := by
      rw [map_mul, dh_cMon y c hc, _root_.mul_one, e₃, e₂]
      rfl
    refine ⟨D₁ + D₂, _, _, hg, hh, ?_, ?_⟩
    · rw [mem_Wp_iff tie hp hh, d₁, not_not]
      exact hu
    · rw [aeval_eq_dh_mul y c hc hg, aeval_eq_dh_mul y c hc hh, d₁, d₂]
      ring
  · rintro ⟨d, g, h, hg, hh, hW, e⟩
    rw [mem_Wp_iff tie hp hh, not_not] at hW
    rw [aeval_eq_dh_mul y c hc hg, aeval_eq_dh_mul y c hc hh, ← _root_.mul_assoc] at e
    have e' := mul_right_cancel₀ (h0 d) e
    have : a = dh y c g * (dh y c h)⁻¹ := by
      rw [e', _root_.mul_assoc, mul_inv_cancel₀ hW.1, _root_.mul_one]
    rw [this]
    exact mul_mem (dh_mem hp g) hW.2.2
