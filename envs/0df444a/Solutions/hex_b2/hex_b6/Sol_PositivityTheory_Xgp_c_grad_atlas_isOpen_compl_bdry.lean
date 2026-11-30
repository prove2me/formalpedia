-- Prove2me | solution 1 for PositivityTheory.Xgp.c_grad_atlas.isOpen_compl_bdry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:58:46.38322+00:00
-- url     : https://prove2.me/submissions/ceb91df2-6b55-4838-837c-e1d8daf9d2f4

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_d8.hex_8f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCGradAtlas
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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_grad_atlas
namespace PositivityTheory.Xgp.c_grad_atlas
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (L : LocPot X)
    (s : X → X → ℂ) (hs : IsSection A L s) : IsOpen (bdry s)ᶜ := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hx' : s x x ≠ 0 := hx
  obtain ⟨j, hj⟩ := A.cover x
  have hf := hs.1 x j
  have hmem : (A.chart j) x ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (L.U x) := by
    refine ⟨(A.chart j).map_source hj, ?_⟩
    simp only [Set.mem_preimage, (A.chart j).left_inv hj]
    exact L.mem_U x
  have hc1 : ContinuousAt (s x ∘ (A.chart j).symm) ((A.chart j) x) := (hf _ hmem).continuousAt
  have hc2 : ContinuousAt ((s x ∘ (A.chart j).symm) ∘ (A.chart j)) x :=
    hc1.comp ((A.chart j).continuousAt hj)
  have heq : ((s x ∘ (A.chart j).symm) ∘ (A.chart j)) =ᶠ[𝓝 x] s x := by
    filter_upwards [(A.chart j).open_source.mem_nhds hj] with y hy
    simp [(A.chart j).left_inv hy]
  have hc : ContinuousAt (s x) x := hc2.congr heq
  have hne : ∀ᶠ y in 𝓝 x, s x y ≠ 0 := hc.eventually_ne hx'
  filter_upwards [hne, (L.isOpen_U x).mem_nhds (L.mem_U x)] with y hy hyU
  show s y y ≠ 0
  intro h0
  have key := hs.2 x y y ⟨hyU, L.mem_U y⟩
  rw [h0, norm_zero, zero_mul] at key
  have : 0 < ‖s x y‖ * Real.exp (-L.φ x y) := mul_pos (norm_pos_iff.mpr hy) (Real.exp_pos _)
  linarith
end PositivityTheory.Xgp.c_grad_atlas
