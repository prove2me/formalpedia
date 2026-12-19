-- Prove2me | solution 1 for CVQKD.Discrete.completeReference_meas
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:24.794046+00:00
-- url     : https://prove2.me/submissions/7269ddeb-bbcd-46ce-83f6-4f21bd4333c4

import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_d6.hex_a9.Def_CVQKD_Discrete_Contracted_Reference
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_d6.hex_29.Thm_CVQKD_TraceClass_HermitianTC_continuous_sandwichMap_joint

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem solution {B : X → H →L[ℂ] H} {ρ : X → HermitianTC H}
    (hb : AEStronglyMeasurable B μ) (hr : AEStronglyMeasurable ρ μ) :
    AEStronglyMeasurable (fun x => completeReference (B x) (ρ x)) μ := by
  have he : AEStronglyMeasurable (fun x => sandwichMap (B x) (ρ x)) μ :=
    continuous_sandwichMap_joint.comp_aestronglyMeasurable (hb.prodMk hr)
  exact he.add ((aestronglyMeasurable_const.sub he.norm).smul hr)
