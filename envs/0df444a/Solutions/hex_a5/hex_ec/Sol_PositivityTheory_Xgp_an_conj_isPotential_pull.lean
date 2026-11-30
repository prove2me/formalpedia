-- Prove2me | solution 1 for PositivityTheory.Xgp.an_conj.isPotential_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:48:38.193495+00:00
-- url     : https://prove2.me/submissions/999e1088-6ff0-400f-bbb8-586021832efa

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
import Theorems.hex_61.hex_63.Thm_PositivityTheory_Xgp_an_conj_smoothOn_pull
import Theorems.hex_47.hex_97.Thm_GlobalTheory_CompanionTheory_Ar_Giv_smoothOn_pull
import Theorems.hex_64.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_PB_Cj_holoOn_conj_comp
import Theorems.hex_5f.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_pullback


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
    {P : LocPot X} (hP : IsPotential A P) : IsPotential A (P.pullback c hc) := by
  refine ⟨fun x => smoothOn_pull hc ha (P.isOpen_U _) (hP.1 (c x)), fun x x' y hy => ?_⟩
  obtain ⟨W, hW, hyW, G, hG, hGe⟩ := hP.2 (c x) (c x') (c y) hy
  refine ⟨c ⁻¹' W, hW.preimage hc, hyW, _, Cj.holoOn_conj_comp c hc ha hG, fun z hz => ?_⟩
  rw [Complex.conj_re]
  exact hGe (c z) hz
end PositivityTheory.Xgp.an_conj
