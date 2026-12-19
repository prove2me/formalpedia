-- Prove2me | solution 1 for CVQKD.HolevoScore.KernelProtocol.acceptedKernel_weight_partition
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:26:50.611481+00:00
-- url     : https://prove2.me/submissions/2e6f1f3c-2b88-418f-b16d-492497d2e1d5

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_42.hex_bf.Def_CVQKD_HolevoScore_Kernel_Correctness
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_40.hex_8a.Thm_CVQKD_HolevoScore_KernelProtocol_goodAccepted_iff

noncomputable section

/-! Incorrect reconciliation for the actual fixed protocol. Its independent
verification seed is sampled after the Option-valued guess, and the actual
certified-box/Bob acceptance may depend arbitrarily on the full records.
No independence of decoding and parameter estimation is used. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
open CVQKD.HolevoScore.KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)

theorem solution
    (i : RawTargets n × P.PublicTranscript) (xy : Records n) :
    P.acceptedKernel.weight i xy = P.goodKernel.weight i xy + P.badKernel.weight i xy := by
  simp only [acceptedKernel, goodKernel, badKernel, randomizedSelectionKernel, Set.mem_ofPred_eq]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  simp only [P.goodAccepted_iff a.1 a.2 xy]
  by_cases ha : P.accepted a.1 a.2 xy <;>
    by_cases hg : P.guess a.1 xy = some a.1 <;>
    by_cases ho : P.output a.1 a.2 xy = i <;> simp [ha, hg, ho]
