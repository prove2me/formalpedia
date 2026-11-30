-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.Proj.exists_holoMap_of_local_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:17:36.568328+00:00
-- url     : https://prove2.me/submissions/f941456e-e1a4-4f0f-991e-9c09e508d5c8

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_af.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogResolutionFunctorialHolomorphic
import Theorems.hex_b9.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_not_mem_mcPts_top
import Theorems.hex_f0.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_continuous_of_orbit
import Theorems.hex_90.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_PB_Proj_analytic_of_orbit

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
    (hμ : ∀ y q, B.HoloOn (V y) fun u => μ y u q) (hmem : ∀ y, ∀ u ∈ V y, μ y u ∈ mcPts P)
    (hc : ∀ y y', ∀ u ∈ V y ∩ V y', SameOrbit (μ y u) (μ y' u)) :
    ∃ h : Y → R.X, HoloMap B R.A h ∧ ∀ y, SameOrbit (R.lift (h y) (h y)) (μ y y) := by
  have hex : ∀ y, ∃ x, SameOrbit (R.lift x x) (μ y y) := fun y =>
    R.surj _ (hmem y y (hVm y)) (not_mem_mcPts_top _)
  choose h hh using hex
  have hcont := continuous_of_orbit R B hVo hVm hμ hmem hc hh
  exact ⟨h, ⟨hcont, analytic_of_orbit R B hVo hVm hμ hc hh hcont⟩, hh⟩
end GlobalTheory.CompanionTheory.Ar.PB.Proj
