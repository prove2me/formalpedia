-- Prove2me | solution 1 for PositivityTheory.Xgp.an_conj.isPsh_of_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:39:36.28403+00:00
-- url     : https://prove2.me/submissions/919ab4eb-0e56-4f5d-a1ab-3f752023d5fc

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
import Theorems.hex_e6.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isPsh_of_phi_eq
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_d3.hex_19.Thm_ReciprocityTheory_AnForm_M_potential_contDiffAt_chart
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
import Theorems.hex_d7.hex_53.Thm_ReciprocityTheory_AnForm_levi_re_analytic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.an_conj
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Xgp.an_conj
theorem _root_.solution {A : FinHolAtlas e X} {P Q : LocPot X} (hP : IsPotential A P) (hQ : IsPotential A Q)
    (h : ∀ x, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ G : X → ℂ, A.HoloOn V G ∧
      ∀ y ∈ V, Q.φ x y = P.φ x y + (-1 / 2) * (G y).re) (hp : IsPsh A P) : IsPsh A Q := by
  choose V hV hxV G hG hGe using h
  let Q2 : LocPot X := ⟨fun x => V x ∩ P.U x, fun x => (hV x).inter (P.isOpen_U x),
    fun x => ⟨hxV x, P.mem_U x⟩, Q.φ⟩
  refine GlobalTheory.CompanionTheory.Ar.Giv.isPsh_of_phi_eq (P := Q2) hQ rfl ?_
  intro x j y hy w
  have hGa : AnalyticAt ℂ (G x ∘ (A.chart j).symm) y := hG x j y ⟨hy.1, hy.2.1⟩
  have hev : (Q.φ x ∘ (A.chart j).symm) =ᶠ[𝓝 y] fun v =>
      (P.φ x ∘ (A.chart j).symm) v + (-1 / 2) * ((G x ∘ (A.chart j).symm) v).re := by
    filter_upwards [((A.chart j).isOpen_inter_preimage_symm (hV x)).mem_nhds ⟨hy.1, hy.2.1⟩] with v hv
    exact hGe x _ hv.2
  have hRe : ContDiffAt ℝ 2 (fun v => ((G x ∘ (A.chart j).symm) v).re) y :=
    Complex.reCLM.contDiff.contDiffAt.comp y (hGa.restrictScalars (𝕜 := ℝ)).contDiffAt
  show 0 ≤ levi (Q.φ x ∘ (A.chart j).symm) y w
  rw [levi_congr hev, levi_add_smul _ (potential_contDiffAt_chart hP x j hy.1 hy.2.2) hRe,
    levi_re_analytic hGa, mul_zero, add_zero]
  exact hp x j y ⟨hy.1, hy.2.2⟩ w
end PositivityTheory.Xgp.an_conj
