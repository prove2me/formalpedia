-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Proj.analytic_of_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:07:32.864136+00:00
-- url     : https://prove2.me/submissions/78f7e5f0-aac8-42e0-b58e-22cf9f37674d

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Theorems.hex_43.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_affCoord_eq
import Theorems.hex_b9.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_not_mem_mcPts_top
import Theorems.hex_a9.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_exists_analytic_retraction
import Theorems.hex_c3.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_orbit_ne
import Theorems.hex_0e.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_analyticAt_affCoord
import Theorems.hex_2c.hex_3a.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_local_orbit
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.Proj
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P : Ideal (MRing ι)} {D e : ℕ} (R : AnLogRes P ⊤ D) {Y : Type*} [TopologicalSpace Y]
  (B : FinHolAtlas e Y) {V : Y → Set Y} {μ : Y → Y → (Σ k, ι k) → ℂ} {h : Y → R.X}
namespace GlobalTheory.CompanionTheory.Ar.PB.Proj
theorem _root_.solution (hVo : ∀ y, IsOpen (V y)) (hVm : ∀ y, y ∈ V y)
    (hμ : ∀ y q, B.HoloOn (V y) fun u => μ y u q)
    (hc : ∀ y y', ∀ u ∈ V y ∩ V y', SameOrbit (μ y u) (μ y' u))
    (hh : ∀ y, SameOrbit (R.lift (h y) (h y)) (μ y y)) (hcont : Continuous h) (j : Fin B.n)
    (k : Fin R.A.n) : AnalyticOnNhd ℂ (R.A.chart k ∘ h ∘ (B.chart j).symm)
      ((B.chart j).target ∩ (B.chart j).symm ⁻¹' (h ⁻¹' (R.A.chart k).source)) := by
  rintro u ⟨hu, hsrc⟩
  have hsrc' : h ((B.chart j).symm u) ∈ (R.A.chart k).source := hsrc
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ = (B.chart j).symm u := ⟨_, rfl⟩
  rw [← hy₀] at hsrc'
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = h y₀ := ⟨_, rfl⟩
  rw [← hx₀] at hsrc'
  have hz₀ := R.mem x₀ x₀ (R.mem_U x₀)
  choose p hp using hz₀.1
  have hlw : (R.A.chart k).symm (R.A.chart k x₀) = x₀ := (R.A.chart k).left_inv hsrc'
  have hA : AnalyticAt ℂ (fun w => affCoord p (R.lift x₀ ((R.A.chart k).symm w)))
      (R.A.chart k x₀) :=
    analyticAt_affCoord R.A (R.holo x₀) k ((R.A.chart k).map_source hsrc')
      (by rw [hlw]; exact R.mem_U x₀) p (by rw [hlw]; exact hp)
  obtain ⟨G, hG, hGl⟩ := exists_analytic_retraction hA
    (R.immersion x₀ (not_mem_mcPts_top _) p hp k hsrc')
  have horb : SameOrbit (R.lift x₀ x₀) (μ y₀ y₀) := by rw [hx₀]; exact hh y₀
  have hB : AnalyticAt ℂ (fun u' => affCoord p (μ y₀ ((B.chart j).symm u'))) u :=
    analyticAt_affCoord B (hμ y₀) j hu (by rw [← hy₀]; exact hVm y₀) p
      (by rw [← hy₀]; exact fun k' => orbit_ne horb (hp k'))
  have hbu : affCoord p (μ y₀ ((B.chart j).symm u)) =
      affCoord p (R.lift x₀ ((R.A.chart k).symm (R.A.chart k x₀))) := by
    rw [hlw, ← hy₀]
    exact (affCoord_eq horb p).symm
  have hGb : AnalyticAt ℂ (G ∘ fun u' => affCoord p (μ y₀ ((B.chart j).symm u'))) u := by
    refine AnalyticAt.comp ?_ hB
    simp only [hbu]
    exact hG
  refine hGb.congr ?_
  have c1 : ContinuousAt (B.chart j).symm u := (B.chart j).continuousAt_symm hu
  have e1 : ∀ᶠ u' in 𝓝 u, (B.chart j).symm u' ∈ V y₀ :=
    c1.eventually_mem ((hVo y₀).mem_nhds (by rw [← hy₀]; exact hVm y₀))
  have c2 : ContinuousAt (fun u' => h ((B.chart j).symm u')) u := hcont.continuousAt.comp c1
  have e2 : ∀ᶠ u' in 𝓝 u, h ((B.chart j).symm u') ∈ R.U x₀ ∩ (R.A.chart k).source :=
    c2.eventually_mem (((R.isOpen_U x₀).inter (R.A.chart k).open_source).mem_nhds
      (by rw [← hy₀, ← hx₀]; exact ⟨R.mem_U _, hsrc'⟩))
  have c3 : Tendsto (fun u' => R.A.chart k (h ((B.chart j).symm u'))) (𝓝 u)
      (𝓝 (R.A.chart k x₀)) := by
    have := ((R.A.chart k).continuousAt hsrc').tendsto
    refine this.comp ?_
    have t := c2.tendsto
    rwa [← hy₀, ← hx₀] at t
  have e3 := c3.eventually hGl
  filter_upwards [e1, e2, e3] with u' h1 h2 h3
  simp only [Function.comp]
  rw [← h3, (R.A.chart k).left_inv h2.2]
  exact congrArg G (affCoord_eq (local_orbit R hVm hc hh h2.1 h1) p).symm
end GlobalTheory.CompanionTheory.Ar.PB.Proj
