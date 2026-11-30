-- Prove2me | solution 1 for PositivityTheory.Xgp.an_conj.smoothOn_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:23:37.812863+00:00
-- url     : https://prove2.me/submissions/a9ba8ca3-05f0-43d3-b037-44ce8c05ccb5

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
import Theorems.hex_22.hex_b5.Thm_PositivityTheory_Xgp_an_conj_cj_apply
import Theorems.hex_0c.hex_18.Thm_PositivityTheory_Xgp_an_conj_ev_eq
import Theorems.hex_75.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Giv_contDiffAt_of_smoothOn
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm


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
theorem _root_.solution {A : FinHolAtlas e X} {c : X → X} (hc : Continuous c) (ha : Anti A c)
    {U : Set X} (hU : IsOpen U) {f : X → ℝ} (hf : A.SmoothOn U f) : A.SmoothOn (c ⁻¹' U) (f ∘ c) := by
  intro j t ht
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨k, hk⟩ := A.cover (c ((A.chart j).symm t))
  have h1 := GlobalTheory.CompanionTheory.Ar.Giv.contDiffAt_of_smoothOn hU hf k ((A.chart k).map_source hk)
    (by rw [(A.chart k).left_inv hk]; exact ht.2)
  have h2 : ContDiffAt ℝ ∞ (fun z => star (A.chart k (c ((A.chart j).symm z)))) t :=
    ((ha j k t ⟨ht.1, hk⟩).contDiffAt (n := ∞)).restrict_scalars ℝ
  have h3 : ContDiffAt ℝ ∞ ((f ∘ (A.chart k).symm) ∘ cj e) (star (A.chart k (c ((A.chart j).symm t)))) :=
    ContDiffAt.comp _ (by rw [cj_apply, star_star]; exact h1) (cj e).contDiff.contDiffAt
  exact (ContDiffAt.comp t h3 h2).congr_of_eventuallyEq (ev_eq hc f j k ht.1 hk)
end PositivityTheory.Xgp.an_conj
