-- Prove2me | solution 1 for OAI.Problem356.LocalImplicit.AnalyticStationaryCharts.exists_restrict_state
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T21:41:59.268265+00:00
-- url     : https://prove2.me/submissions/5faa04c1-2f12-4d52-bf80-46ca3a611f28

import Mathlib
import Definitions.hex_dd.hex_ab.Def_CoulombCounterexample
import Definitions.hex_aa.hex_91.Def_OAI_Analysis_CoulombTransport_AxisHessian
import Definitions.hex_96.hex_c1.Def_OAI_Analysis_CoulombTransport_BranchCoupling
import Definitions.hex_e4.hex_da.Def_OAI_Analysis_CoulombTransport_CoulombEstimates
import Definitions.hex_8c.hex_12.Def_OAI_Analysis_CoulombTransport_BranchSeparation
import Definitions.hex_b8.hex_24.Def_OAI_Analysis_CoulombTransport_GraphBridge
import Definitions.hex_a3.hex_dd.Def_OAI_Analysis_CoulombTransport_DualCertificate
import Definitions.hex_1f.hex_17.Def_OAI_Analysis_CoulombTransport_OptimalLocalization
import Definitions.hex_ad.hex_4e.Def_OAI_Analysis_CoulombTransport_Calibration
import Definitions.hex_9f.hex_44.Def_OAI_Analysis_CoulombTransport_CertificateAttainment
import Definitions.hex_f6.hex_b4.Def_OAI_Analysis_CoulombTransport_SplitMeasure
import Definitions.hex_e5.hex_a7.Def_OAI_Analysis_CoulombTransport_PartitionLabel
import Definitions.hex_17.hex_ab.Def_OAI_Analysis_CoulombTransport_CenterCertificate
import Definitions.hex_db.hex_bb.Def_OAI_Analysis_CoulombTransport_CommonBranches
import Definitions.hex_68.hex_ab.Def_OAI_Analysis_CoulombTransport_DensityMeasure
import Definitions.hex_2f.hex_09.Def_OAI_Analysis_CoulombTransport_ComponentPotential
import Definitions.hex_eb.hex_77.Def_OAI_Analysis_CoulombTransport_LocalImplicit

open OAI OAI.Problem356 OAI.Problem356.LocalImplicit OAI.Problem356.LocalImplicit.AnalyticStationaryCharts
universe uP uS
open Filter Set
open scoped Topology ContDiff
variable {P : Type uP} {S : Type uS}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
variable {G : P × (S × S) → S × S} {p : P} {s : S × S}


omit [CompleteSpace P] [CompleteSpace S]
theorem solution
    (c : AnalyticStationaryCharts G p s) (W : Set (S × S))
    (hW : IsOpen W) (hsW : s ∈ W) (hWV : W ⊆ c.stateDomain) :
    ∃ d : AnalyticStationaryCharts G p s,
      d.stateDomain = W ∧ d.central.source ⊆ c.central.source ∧
      (d.central : P → S) = c.central ∧ (d.opposite : P → S) = c.opposite := by
  set U : Set P := c.central.source ∩ (fun y => (c.central y, c.opposite y)) ⁻¹' W with hUdef
  have hcont : ContinuousOn (fun y => (c.central y, c.opposite y)) c.central.source :=
    c.central.continuousOn.prodMk (c.source_eq ▸ c.opposite.continuousOn)
  have hU : IsOpen U := hcont.isOpen_inter_preimage c.central.open_source hW
  have hUs : U ⊆ c.central.source := fun y hy => hy.1
  have hUs' : U ⊆ c.opposite.source := c.source_eq ▸ hUs
  have hsrc : (c.central.restrOpen U hU).source = U := by
    rw [OpenPartialHomeomorph.restrOpen_source]; exact Set.inter_eq_right.mpr hUs
  have hsrc' : (c.opposite.restrOpen U hU).source = U := by
    rw [OpenPartialHomeomorph.restrOpen_source]; exact Set.inter_eq_right.mpr hUs'
  refine ⟨{
    central := c.central.restrOpen U hU
    opposite := c.opposite.restrOpen U hU
    source_eq := by rw [hsrc, hsrc']
    point_mem := by
      rw [hsrc]
      refine ⟨c.point_mem, ?_⟩
      show (c.central p, c.opposite p) ∈ W
      rw [c.central_value, c.opposite_value]; exact hsW
    central_value := c.central_value
    opposite_value := c.opposite_value
    stateDomain := W
    stateDomain_open := hW
    state_mem := hsW
    mapsTo_state := by
      rw [hsrc]; intro y hy; exact hy.2
    stationary := by
      rw [hsrc]; intro y hy; exact c.stationary y hy.1
    unique_zero := by
      rw [hsrc]; intro y hy z hz; exact c.unique_zero y hy.1 z (hWV hz)
    central_analytic := by
      rw [hsrc]; exact c.central_analytic.mono hUs
    central_inverse_analytic := c.central_inverse_analytic.mono fun y hy => hy.1
    opposite_analytic := by
      rw [hsrc']; exact c.opposite_analytic.mono hUs'
    opposite_inverse_analytic := c.opposite_inverse_analytic.mono fun y hy => hy.1 }, rfl, ?_, rfl, rfl⟩
  show (c.central.restrOpen U hU).source ⊆ c.central.source
  rw [hsrc]; exact hUs

