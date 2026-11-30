-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.proposition_4_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:40:53.994406+00:00
-- url     : https://prove2.me/submissions/d772910d-850e-4b8e-8721-c90080ace71c

import Mathlib
import Definitions.hex_fb.hex_9c.Def_BFL_Run
import Theorems.hex_f6.hex_86.Thm_BatchedFacilityLocation_Nonuniform_lemma_4_2
import Theorems.hex_29.hex_21.Thm_BatchedFacilityLocation_Nonuniform_lemma_4_5
open MeasureTheory
open scoped ENNReal
open BatchedFacilityLocation.Nonuniform
namespace BFLG48
theorem Ex_sum_le {S : Type*} [Fintype S] [MetricSpace S] {f : S → ℝ} {I : Instance S}
    {ι : Type*} (s : Finset ι)
    (X : ι → Equiv.Perm (Fin I.B) → Equiv.Perm (Fin I.n) → (Fin I.n → Lev f → ℝ) → ℝ≥0∞) :
    ∑ k ∈ s, Ex f I (X k) ≤ Ex f I (fun σ τ U => ∑ k ∈ s, X k σ τ U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact bot_le
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    calc Ex f I (X a) + ∑ k ∈ s, Ex f I (X k)
        ≤ Ex f I (X a) + Ex f I (fun σ τ U => ∑ k ∈ s, X k σ τ U) := by gcongr
      _ ≤ Ex f I (fun σ τ U => X a σ τ U + ∑ k ∈ s, X k σ τ U) := Lib.Ex_add_le
      _ = Ex f I (fun σ τ U => ∑ k ∈ insert a s, X k σ τ U) := by
          congr 1; funext σ τ U; rw [Finset.sum_insert ha]
end BFLG48
open BFLG48 in
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (tb : TieBreak S) (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (I : Instance S) (hI : I.Valid) (c : S) (C : Finset (Fin I.n)) :
    Ex f I (ALGC tb f I C) ≤
      34 * ENNReal.ofReal (connC I.loc c C) + 12 * Ex f I (WC tb f I c C) := by
  classical
  have h42 := lemma_4_2 tb f hf I hI c C
  have hsplit : Ex f I (fun σ τ U => ∑ i ∈ C, Y tb f I c σ τ U i) =
      ∑ b, Ex f I (fun σ τ U => ∑ i ∈ C.filter (fun i => I.batch i = b), Y tb f I c σ τ U i) := by
    rw [← Lib.Ex_sum]
    · congr 1; funext σ τ U
      exact (Finset.sum_fiberwise C I.batch (fun i => Y tb f I c σ τ U i)).symm
    · intro b σ τ
      exact Finset.measurable_sum _ (fun i _ => Lib.measurable_Y tb f I c σ τ i)
  have h45 : ∀ b, Ex f I (fun σ τ U => ∑ i ∈ C.filter (fun i => I.batch i = b),
      Y tb f I c σ τ U i) ≤ 6 * Ex f I (Wb tb f I c C b) +
        14 * ENNReal.ofReal (connC I.loc c (C.filter (fun i => I.batch i = b))) :=
    fun b => lemma_4_5 tb f hf I hI c C b
  have hW : ∑ b, Ex f I (Wb tb f I c C b) ≤ Ex f I (WC tb f I c C) := by
    have := Ex_sum_le (f := f) (I := I) Finset.univ (fun b => Wb tb f I c C b)
    exact this
  have hconn : ∑ b, ENNReal.ofReal (connC I.loc c (C.filter (fun i => I.batch i = b))) =
      ENNReal.ofReal (connC I.loc c C) := by
    rw [← ENNReal.ofReal_sum_of_nonneg]
    · congr 1
      unfold connC
      exact Finset.sum_fiberwise C I.batch (fun i => dist c (I.loc i))
    · intro b _
      unfold connC
      exact Finset.sum_nonneg (fun i _ => dist_nonneg)
  calc Ex f I (ALGC tb f I C)
      ≤ 6 * ENNReal.ofReal (connC I.loc c C) +
          2 * Ex f I (fun σ τ U => ∑ i ∈ C, Y tb f I c σ τ U i) := h42
    _ ≤ 6 * ENNReal.ofReal (connC I.loc c C) +
          2 * ∑ b, (6 * Ex f I (Wb tb f I c C b) +
            14 * ENNReal.ofReal (connC I.loc c (C.filter (fun i => I.batch i = b)))) := by
        rw [hsplit]; gcongr with b; exact h45 b
    _ = 6 * ENNReal.ofReal (connC I.loc c C) +
          (12 * ∑ b, Ex f I (Wb tb f I c C b) +
            28 * ∑ b, ENNReal.ofReal (connC I.loc c (C.filter (fun i => I.batch i = b)))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add, ← mul_assoc,
          ← mul_assoc]
        norm_num
    _ ≤ 6 * ENNReal.ofReal (connC I.loc c C) +
          (12 * Ex f I (WC tb f I c C) + 28 * ENNReal.ofReal (connC I.loc c C)) := by
        rw [hconn]; gcongr
    _ = 34 * ENNReal.ofReal (connC I.loc c C) + 12 * Ex f I (WC tb f I c C) := by
        rw [show (34 : ℝ≥0∞) = 6 + 28 by norm_num, add_mul]; ring
