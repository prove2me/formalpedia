-- Prove2me | solution 1 for GlobalTheory.Proof.DualMatrixMetricMeans.not_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:51:00.339899+00:00
-- url     : https://prove2.me/submissions/44c84b6e-4c96-44f3-afc0-10aa3a185a6d

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_a3.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_InfinitePlaceDepthSums
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
import Theorems.hex_27.hex_e1.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_infinitePlaceBound_iff
import Theorems.hex_9f.hex_1f.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_log_numB
import Theorems.hex_70.hex_a7.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_numL_add_le
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_47.hex_74.Thm_Formalism_L2_Indef_Tree_Sig0_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix MatrixOrder ComplexOrder
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.PairingDivisionLocalBalance Formalism.HN GlobalTheory.IndefiniteRowSideFullHecke.InfinitePlaceDepthSums
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.DualMatrixMetricMeans
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace GlobalTheory.Proof.DualMatrixMetricMeans
theorem _root_.solution [IsTotallyComplex K] (hW : Df.WF) (S : IndefRows Df) (O : FunData K Df)
    (XM : InfinitePlace K → Matrix (Fin O.n) (Fin O.n) ℂ)
    (vm : (Fin (Df.nV Bs.μ0) → K) →ₗ[K] Module.Dual K (Fin O.n → K))
    (E : Type) [Field E] [NumberField E] [IsCMField E]
    (hl : LinTie O XM vm) (hf : O.f = numF E) (hm : O.m = Fintype.card Bs.J) (hm0 : 0 < O.m) (hT : TestMap Df XM vm) :
    ∃ C x ε : ℝ, 0 < C ∧ 1 ≤ x ∧ LeafIP S.toIndefData O C (numB x ε) ∧
      ∀ S0 e, ¬ MeanBounds C hW S XM vm E S0 e O.k O.tt x ε := by
  have hf1 : (1 : ℝ) ≤ O.f := by
    rw [hf]; exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ (maximalRealSubfield E))
  have hm1 : (1 : ℝ) ≤ O.m := by exact_mod_cast hm0
  have hN1 : (1 : ℝ) ≤ O.N := by
    have : 1 ≤ O.N := le_add_left (Nat.mul_pos hm0 (Nat.succ_pos _))
    exact_mod_cast this
  set A := meanInf K (logNormV_sq Df XM vm)
  set B := meanInf K (lamMin hW S)
  set C : ℝ := 1 + |A| + |B| with hC
  have hC1 : 1 ≤ C := by have := abs_nonneg A; have := abs_nonneg B; linarith
  have hL : numL (Real.exp 3) 0 = 1 := Real.rpow_zero _
  have hb1 : 1 ≤ numB (Real.exp 3) 0 := Real.one_le_exp (by rw [hL]; norm_num)
  have hx : 1 ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
  have hP : (1 : ℝ) ≤ O.f * O.m * (O.N : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf1 hm1) (one_le_pow₀ hN1)
  have hCP : C ≤ C * (O.f * O.m * (O.N : ℝ) ^ 2) := le_mul_of_one_le_right (by linarith) hP
  refine ⟨C, Real.exp 3, 0, by linarith, hx, ?_, fun S0 e h => ?_⟩
  · rw [infinitePlaceBound_iff hW S O hl, log_numB, hL]
    refine ⟨fun _ => ?_, ?_⟩
    · have hQ : (1 : ℝ) ≤ O.f * O.m * O.N * numB (Real.exp 3) 0 :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le hf1 hm1) hN1) hb1
      have h1 : C ≤ C * (O.f * O.m * O.N * numB (Real.exp 3) 0) := le_mul_of_one_le_right (by linarith) hQ
      have hS := Sig0_nonneg O C (numB (Real.exp 3) 0)
      have h2 : 0 ≤ C * (O.m : ℝ) ^ 2 * (O.N : ℝ) ^ 2 * O.Sig0 C (numB (Real.exp 3) 0) := by positivity
      change A ≤ _
      linarith [le_abs_self A, abs_nonneg B]
    · linarith [neg_abs_le B, abs_nonneg A]
  · have h2 := (h hx hT).2.2.1
    rw [← hf, ← hm, hL] at h2
    change -(3 * C * O.f * O.m * (O.N : ℝ) ^ 2 * 1) ≤ -(C * O.f * O.m * (O.N : ℝ) ^ 2 * _) at h2
    have h3 := numL_add_le E 0 (Real.exp_pos 3)
    rw [hL, Real.log_exp] at h3
    have h4 : 0 ≤ C * (O.f * O.m * (O.N : ℝ) ^ 2) * (numLa E (Real.exp 3) 0 - 4) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
end GlobalTheory.Proof.DualMatrixMetricMeans
