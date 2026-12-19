-- Prove2me | solution 1 for CVQKD.Discrete.protected_bound
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:26:44.295435+00:00
-- url     : https://prove2.me/submissions/174aa3d5-64dd-49e4-a53d-e42af443664b

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_fa.hex_c3.Def_CVQKD_Discrete_Assembly_Rotate
import Definitions.hex_94.hex_c9.Def_CVQKD_Discrete_Assembly_Uniform
import Definitions.hex_a8.hex_a7.Def_CVQKD_Discrete_Assembly_Wave
import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry
import Theorems.hex_34.hex_40.Thm_CVQKD_Discrete_bobFactor_le
import Theorems.hex_0a.hex_82.Thm_CVQKD_Discrete_filtered_frame
import Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

private theorem single_row {v : J → H} {c : ℝ} {ρ : HermitianTC H} (ht : realTrace ρ = 1)
    (h : (∑ j, rankOne ℂ (v j) (v j)) ≤ c • operator ρ) (j : J) :
    ‖v j‖^2 ≤ c := by
  have hp : Positive (c • ρ - ∑ j, rankOneHermitian (v j)) := by
    rw [← operator_le_iff_positive_sub,map_smul,map_sum]
    exact h
  have hh := hp.trace_nonneg
  simp only [map_sub,map_smul,map_sum,rankOneHermitian_trace,smul_eq_mul,ht,mul_one] at hh
  exact (Finset.single_le_sum (f := fun i => ‖v i‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (sub_nonneg.mp hh)

variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
  {R : ℝ} (hR : 0 < R)
include hΛ hn
end CVQKD.Discrete
end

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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (hn : 0 < n)
  {R : ℝ} (hR : 0 < R)
include hΛ hn
include hR

theorem solution (L : Levels m →L[ℂ] Levels m) (U : ModeUnitary n)
    (r : Words n m) (y : Outcome n) :
    ‖rotatedRow L U (filteredWave n R Λ) r y‖^2 ≤ filterConstant n L R := by
  rw [rotatedRow,filteredWave,dif_pos (scaled_marginal_positive hΛ hn hR),
    smul_apply,norm_smul,mul_pow]
  refine (mul_le_of_le_one_left (sq_nonneg _) (bobFactor_le hΛ _)).trans ?_
  exact single_row (eveMarginal_trace n hn Λ hΛ)
    (filtered_frame hΛ hn hR L (secondQuantizationEquiv U) (outcomeAction n U y)) r
