-- Prove2me | solution 1 for CVQKD.Discrete.cellCost_witness
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:18:35.509729+00:00
-- url     : https://prove2.me/submissions/40d9e5c2-1a88-450c-b12b-199532a0c227

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_9e.hex_0e.Def_CVQKD_Discrete_Matching_Cost
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (hn : 4 ∣ n) (q : Quantization) (g : Sample n m → HermitianTC E)
    {A : ℝ} {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x))
    (hm : (∫ x, realTrace (f x) ∂sampleMeasure n m) ≤ 1) (hc : CellBound hn q f A) :
    cellCost hn q g A ≤ ∫ x, ‖g x - f x‖ ∂sampleMeasure n m := by
  apply csInf_le _ (show _ ∈ cellCosts hn q g A from ⟨f,hf,hp,hm,hc,rfl⟩)
  refine ⟨0,?_⟩
  rintro d ⟨_,_,_,_,_,rfl⟩
  exact integral_nonneg (fun _ => norm_nonneg _)
