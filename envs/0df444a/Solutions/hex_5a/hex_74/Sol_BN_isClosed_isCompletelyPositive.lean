-- Prove2me | solution 1 for BN.isClosed_isCompletelyPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:14:17.831156+00:00
-- url     : https://prove2.me/submissions/9bea4715-975c-476b-9341-8f3b07bc1b25

import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Sequences
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Theorems.hex_85.hex_cf.Thm_BN_trace_sum_vecMulVec
import Theorems.hex_a4.hex_2c.Thm_BN_IsCompletelyPositive_exists_repr_of_card
import Theorems.hex_a4.hex_8d.Thm_BN_continuous_sum_vecMulVec

set_option autoImplicit true
open Matrix Set Filter
open scoped Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n]
set_option linter.unusedSectionVars false
namespace BN
theorem _root_.solution :
    IsClosed {C : Matrix n n ℝ | IsCompletelyPositive C} := by
  refine IsSeqClosed.isClosed ?_
  intro seq C hseq hlim
  set N := Fintype.card n * Fintype.card n
  choose p hp_heq using fun k : ℕ ↦ (hseq k).exists_repr_of_card
  have hp : ∀ k a i, 0 ≤ p k a i := fun k ↦ (hp_heq k).1
  have heq : ∀ k, seq k = ∑ a, vecMulVec (p k a) (p k a) := fun k ↦ (hp_heq k).2
  have htr : Tendsto (fun k ↦ (seq k).trace) atTop (𝓝 C.trace) :=
    ((continuous_id (X := Matrix n n ℝ)).matrix_trace.tendsto C).comp hlim
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp htr 1 one_pos
  let M : ℝ := |C.trace| + 1 + ∑ k ∈ Finset.range K, |(seq k).trace|
  have htr_le : ∀ k, (seq k).trace ≤ M := by
    intro k
    dsimp [M]
    have hnn : 0 ≤ (seq k).trace := by
      rw [heq, trace_sum_vecMulVec]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    by_cases hk : k < K
    · have hle : |(seq k).trace| ≤ ∑ i ∈ Finset.range K, |(seq i).trace| :=
        Finset.single_le_sum (fun i _ ↦ abs_nonneg (seq i).trace) (Finset.mem_range.mpr hk)
      calc
        (seq k).trace ≤ |(seq k).trace| := le_abs_self _
        _ ≤ ∑ i ∈ Finset.range K, |(seq i).trace| := hle
        _ ≤ |C.trace| + 1 + ∑ i ∈ Finset.range K, |(seq i).trace| := by
            linarith [abs_nonneg C.trace]
    · have hdist := hK k (le_of_not_gt hk)
      rw [Real.dist_eq] at hdist
      have hlt : (seq k).trace < |C.trace| + 1 := by
        have := (abs_lt.mp hdist).2
        linarith [le_abs_self C.trace]
      have hsum : 0 ≤ ∑ i ∈ Finset.range K, |(seq i).trace| :=
        Finset.sum_nonneg fun i _ ↦ abs_nonneg (seq i).trace
      linarith
  let R : ℝ := √(max M 0)
  have hp_box : ∀ k a i, p k a i ∈ Icc (0 : ℝ) R := by
    intro k a i
    refine ⟨hp k a i, ?_⟩
    have hsq : p k a i ^ 2 ≤ (seq k).trace := by
      rw [heq, trace_sum_vecMulVec]
      refine le_trans ?_ (Finset.single_le_sum
        (fun b _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a))
      exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hle : p k a i ^ 2 ≤ max M 0 :=
      (hsq.trans (htr_le k)).trans (le_max_left _ _)
    refine (sq_le_sq₀ (hp k a i) (Real.sqrt_nonneg _)).1 ?_
    rwa [Real.sq_sqrt (le_max_right M 0)]
  let box : Set (Fin N → n → ℝ) :=
    univ.pi fun _ ↦ univ.pi fun _ ↦ Icc (0 : ℝ) R
  have hbox : IsCompact box :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hp_mem : ∀ k, p k ∈ box := by
    intro k a _ i _
    exact hp_box k a i
  obtain ⟨plim, hplim, φ, hφ, hplim_tendsto⟩ := hbox.tendsto_subseq hp_mem
  have hplim_nonneg : ∀ a i, 0 ≤ plim a i := by
    intro a i
    have hmem : plim ∈ box := hplim
    simp only [box, Set.mem_pi, mem_univ, mem_Icc, forall_true_left] at hmem
    exact (hmem a i).1
  have hlimφ : Tendsto (seq ∘ φ) atTop (𝓝 C) :=
    hlim.comp hφ.tendsto_atTop
  have hsumlim : Tendsto (seq ∘ φ) atTop (𝓝 (∑ a, vecMulVec (plim a) (plim a))) := by
    have hfun : seq ∘ φ =
        (fun q : Fin N → n → ℝ ↦ ∑ a, vecMulVec (q a) (q a)) ∘ p ∘ φ := by
      funext k
      exact heq (φ k)
    rw [hfun]
    exact (continuous_sum_vecMulVec.tendsto plim).comp hplim_tendsto
  have hCeq : C = ∑ a, vecMulVec (plim a) (plim a) :=
    tendsto_nhds_unique hlimφ hsumlim
  exact ⟨N, plim, hplim_nonneg, hCeq⟩
end BN
