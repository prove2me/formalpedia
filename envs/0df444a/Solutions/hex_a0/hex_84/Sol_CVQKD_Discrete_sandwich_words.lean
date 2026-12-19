-- Prove2me | solution 1 for CVQKD.Discrete.sandwich_words
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:47:57.914594+00:00
-- url     : https://prove2.me/submissions/2f62a97e-00af-47ab-b0c5-5ee6fe568621

import Definitions.hex_95.hex_94.Def_CVQKD_Discrete_Assembly_Coefficient
import Definitions.hex_d1.hex_a9.Def_CVQKD_Discrete_Assembly_Combined
import Definitions.hex_38.hex_af.Def_CVQKD_Discrete_Assembly_Pointwise
import Definitions.hex_d6.hex_a9.Def_CVQKD_Discrete_Contracted_Reference
import Definitions.hex_4d.hex_cd.Def_CVQKD_Discrete_Protocol_Expansion
import Definitions.hex_6e.hex_ce.Def_CVQKD_Discrete_Synthesis_Family
import Definitions.hex_c8.hex_a2.Def_CVQKD_Discrete_Synthesis_Integrate
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_97.hex_8e.Thm_CVQKD_Discrete_completeReference_facts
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

theorem solution (B : H →L[ℂ] H) (hb : ‖B‖ ≤ 1) {ρ : HermitianTC H}
    (hp : Positive ρ) (ht : realTrace ρ = 1) {c : ℝ} (hc : 0 ≤ c)
    (w : J → H) (h : (∑ j, rankOne ℂ (w j) (w j)) ≤ c • operator ρ) :
    (∑ j, rankOne ℂ (B (w j)) (B (w j))) ≤ c • operator (completeReference B ρ) := by
  have hh : Positive (c • ρ - ∑ j, rankOneHermitian (w j)) := by
    rw [← operator_le_iff_positive_sub,map_smul,map_sum]
    exact h
  have he := sandwichMap_positive B hh
  rw [map_sub,map_smul,map_sum,← operator_le_iff_positive_sub,map_smul,map_sum] at he
  simp only [sandwichMap_rankOneHermitian] at he
  exact he.trans (smul_le_smul_of_nonneg_left (completeReference_facts B hb ρ hp ht).2.2 hc)
