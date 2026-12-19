-- Prove2me | solution 1 for CVQKD.Discrete.completeReference_facts
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:23.921483+00:00
-- url     : https://prove2.me/submissions/7d5d090c-71c0-4c90-82a6-dd60524824a8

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
import Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub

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

theorem solution (B : H →L[ℂ] H) (hb : ‖B‖ ≤ 1) (ρ : HermitianTC H)
    (hp : Positive ρ) (ht : realTrace ρ = 1) :
    Positive (completeReference B ρ) ∧ realTrace (completeReference B ρ) = 1 ∧
      operator (sandwichMap B ρ) ≤ operator (completeReference B ρ) := by
  have hh := sandwichMap_positive B hp
  have he : ‖sandwichMap B ρ‖ = realTrace (sandwichMap B ρ) := hh.traceNorm_eq
  have h : 0 ≤ 1 - ‖sandwichMap B ρ‖ := by
    rw [he,sub_nonneg]
    exact (sandwichMap_trace_le B hp).trans (by rw [ht,mul_one]; exact pow_le_one₀ (norm_nonneg _) hb)
  refine ⟨hh.add (hp.smul h),?_,?_⟩
  · rw [completeReference,map_add,map_smul,he,ht,smul_eq_mul]
    ring
  · rw [operator_le_iff_positive_sub,completeReference,add_sub_cancel_left]
    exact hp.smul h
