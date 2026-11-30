-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_CuspWeightIntegrable_upperSemicontinuous_ph_9dbaec7c7824
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:47:02.38624+00:00
-- url     : https://prove2.me/submissions/d3036787-fcb9-495c-97a6-c39e49857401

import Mathlib
import Definitions.hex_7a.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpCuspIntegrable
import Definitions.hex_ca.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelLogIntegrable
import Definitions.hex_07.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryNull
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_c5.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpCuspIntegrable
import Theorems.hex_81.hex_54.Thm_P2M_GroundTheory_Heights__Heights_Regular_PotentialCharts_mid_subset_source_96b409876f03


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.LowerBoundFree.CuspWeightIntegrable
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {P : Ideal (MRing ι)} {d : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.CuspWeightIntegrable
theorem _root_.solution {X : Type} [TopologicalSpace X] {A : FinHolAtlas d X}
    (B : GroundTheory.Heights₂.Heights.Regular.BoundedPshData A) : UpperSemicontinuous B.ph := by
  intro x
  obtain ⟨j, hj⟩ := B.cover x
  have hxs : x ∈ (B.chart j).source := B.mid_subset_source j (B.inner_subset_mid j hj)
  have hy : B.chart j x ∈ (B.chart j).target := (B.chart j).map_source hxs
  have hn := (B.chart j).open_target.mem_nhds hy
  have h1 : UpperSemicontinuousAt (fun y => B.q j y + B.ph ((B.chart j).symm y)) (B.chart j x) :=
    fun c hc => by
      have h := ((B.u_psh j).1 _ hy) c hc
      rwa [nhdsWithin_eq_nhds.2 hn] at h
  have h2 : UpperSemicontinuousAt (fun y => -B.q j y) (B.chart j x) :=
    ((B.q_smooth j).continuousOn.continuousAt hn).neg.upperSemicontinuousAt
  have h3 : UpperSemicontinuousAt (fun y => B.ph ((B.chart j).symm y)) (B.chart j x) := by
    have h := h1.add h2
    have e : (fun y => B.q j y + B.ph ((B.chart j).symm y) + -B.q j y) =
        fun y => B.ph ((B.chart j).symm y) := by
      funext y
      ring
    rwa [e] at h
  intro c hc
  have hc' : B.ph ((B.chart j).symm (B.chart j x)) < c := by rwa [(B.chart j).left_inv hxs]
  filter_upwards [((B.chart j).continuousAt hxs).eventually (h3 c hc'),
    (B.chart j).open_source.mem_nhds hxs] with y hy hys
  rwa [(B.chart j).left_inv hys] at hy
end GroundTheory.Heights₂.Heights.LowerBoundFree.CuspWeightIntegrable
