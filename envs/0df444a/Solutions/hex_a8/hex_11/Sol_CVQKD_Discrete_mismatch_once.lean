-- Prove2me | solution 1 for CVQKD.Discrete.mismatch_once
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:15:23.122677+00:00
-- url     : https://prove2.me/submissions/65788f8a-af22-4ffc-9f93-27a7b09a5171

import Definitions.hex_c6.hex_87.Def_CVQKD_Discrete_Matching_ErrorBranch
import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter
import Definitions.hex_4c.hex_82.Def_CVQKD_Discrete_Protocol_Security
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Theorems.hex_02.hex_d0.Thm_CVQKD_Parallel_Extraction_pushforward_blockNorm_le
import Theorems.hex_d3.hex_33.Thm_CVQKD_Security_publicJoint_distance_formula
import Theorems.hex_ae.hex_58.Thm_CVQKD_Security_publicJoint_distance_le
import Theorems.hex_3a.hex_bf.Thm_CVQKD_Security_publicMismatchMass_le

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
namespace CVQKD.Discrete

variable {Z J V Tag Key F A E : Type*} [Fintype Z] [Fintype J] [Fintype V] [Fintype Tag]
  [Fintype Key] [Fintype F] [Fintype A] [DecidableEq Tag] [DecidableEq Key] [Nonempty Key]
  [DecidableEq Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]

omit [SeparableSpace E] in
private theorem matching_cost (ρ : Z × Z → HermitianTC E) (hp : ∀ i, Positive (ρ i)) :
    blockNorm (fun i => ρ i - matching ρ i) = mismatchMass ρ := by
  rw [blockNorm,Fintype.sum_prod_type,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a = b
  · simp [matching,copyKey,h]
  · simp only [matching,copyKey,h,if_false,sub_zero]
    exact (hp (a,b)).traceNorm_eq

omit [SeparableSpace E] [DecidableEq Z] in
private theorem pair_distance (h : Z → Key) (ρ σ : Z × Z → HermitianTC E) :
    (1/2:ℝ) * ‖diagonalAssembly (pairHash h ρ) - diagonalAssembly (correlatedIdeal (pairHash h ρ))‖ ≤
      (1/2:ℝ) * ‖diagonalAssembly (pairHash h σ) - diagonalAssembly (correlatedIdeal (pairHash h σ))‖ +
      blockNorm (fun i => ρ i - σ i) := by
  have hc : blockNorm (fun i => pairHash h ρ i - pairHash h σ i) ≤
      blockNorm (fun i => ρ i - σ i) := by
    unfold pairHash
    rw [← pushforward_sub]
    exact pushforward_blockNorm_le _ _
  have hid := (ideal_distance (pairHash h ρ) (pairHash h σ)).trans hc
  have hd : ‖diagonalAssembly (pairHash h ρ) - diagonalAssembly (pairHash h σ)‖ ≤
      blockNorm (fun i => ρ i - σ i) := by
    rw [← diagonalAssembly_sub,diagonalAssembly_norm]
    exact hc
  rw [norm_sub_rev] at hid
  linarith [norm_sub_le_norm_sub_add_norm_sub (diagonalAssembly (pairHash h ρ))
    (diagonalAssembly (pairHash h σ)) (diagonalAssembly (correlatedIdeal (pairHash h ρ))),
    norm_sub_le_norm_sub_add_norm_sub (diagonalAssembly (pairHash h σ))
      (diagonalAssembly (correlatedIdeal (pairHash h σ))) (diagonalAssembly (correlatedIdeal (pairHash h ρ)))]
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
variable {Z J V Tag Key F A E : Type*} [Fintype Z] [Fintype J] [Fintype V] [Fintype Tag]
  [Fintype Key] [Fintype F] [Fintype A] [DecidableEq Tag] [DecidableEq Key] [Nonempty Key]
  [DecidableEq Z] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
omit [SeparableSpace E]

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p) (h : F → Z → Key)
    (ρ : Z × Z → HermitianTC E) (hρ : ∀ i, Positive (ρ i)) :
    (1/2:ℝ) * ‖publicJointState p h ρ - publicJointIdeal p h ρ‖ ≤
      mismatchMass ρ + secrecyDefect p h (bobMarginal (matching ρ)) := by
  have hg (i : Z × Z) : Positive (matching ρ i) := by
    unfold matching copyKey
    split
    · exact hρ _
    · exact positive_zero
  have hm : mismatchMass (matching ρ) = 0 := by
    unfold mismatchMass
    apply Finset.sum_eq_zero
    intro b _
    apply Finset.sum_eq_zero
    intro a _
    by_cases h : a = b <;> simp [h,matching,copyKey]
  have hx := (publicJoint_distance_le p hp h _ hg).trans
    (add_le_add (publicMismatchMass_le p hp h _ hg) le_rfl)
  rw [hm,zero_add,publicJoint_distance_formula p hp] at hx
  rw [publicJoint_distance_formula p hp,add_comm]
  refine le_trans (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (pair_distance (h i) ρ (matching ρ)) (hp.1 i))) ?_
  simp only [mul_add, Finset.sum_add_distrib,← Finset.sum_mul,hp.2,one_mul,matching_cost ρ hρ]
  exact add_le_add hx le_rfl
