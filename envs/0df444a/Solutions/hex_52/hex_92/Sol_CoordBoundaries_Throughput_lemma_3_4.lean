-- Prove2me | solution 1 for CoordBoundaries.Throughput.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:20:02.619101+00:00
-- url     : https://prove2.me/submissions/59e79340-6b40-4260-b6bb-f5b2daf8fb12

import Mathlib
import Definitions.hex_65.hex_ba.Def_CoordBoundaries_Throughput_Rounding

open Classical

namespace CoordBoundaries.Throughput

theorem l34_aux (a b c d : ℝ) (ha : 1/4 ≤ a) (hb : 1/4 ≤ b) (hab : a + b ≤ 1)
    (hc : 1/4 ≤ c) (hd : 1/4 ≤ d) (hcd : c + d ≤ 1) :
    1 / 16 - 3 / 4 * (((a + b) / 4 - a * b) + ((c + d) / 4 - c * d)) ≤ (a * b) * (c * d) := by
  have h1 : 1/4 ≤ a * b + 3 * ((a + b) / 4 - a * b) := by nlinarith [sq_nonneg (a - b), mul_nonneg (show (0:ℝ) ≤ a + b - 1/2 by linarith) (show (0:ℝ) ≤ 1 - (a + b) by linarith)]
  have h2 : 1/4 ≤ c * d + 3 * ((c + d) / 4 - c * d) := by nlinarith [sq_nonneg (c - d), mul_nonneg (show (0:ℝ) ≤ c + d - 1/2 by linarith) (show (0:ℝ) ≤ 1 - (c + d) by linarith)]
  have hab0 : 0 ≤ a * b := by nlinarith
  have hcd0 : 0 ≤ c * d := by nlinarith
  by_cases h : 1/4 ≤ 3 * (((a + b) / 4 - a * b) + ((c + d) / 4 - c * d))
  · nlinarith
  · push Not at h
    have e1 : 0 ≤ (a + b) / 4 - a * b := by nlinarith
    have e2 : 0 ≤ (c + d) / 4 - c * d := by nlinarith
    have p1 : 1/4 - 3 * ((a + b) / 4 - a * b) ≤ a * b := by linarith
    have p2 : 1/4 - 3 * ((c + d) / 4 - c * d) ≤ c * d := by linarith
    have q1 : 0 ≤ 1/4 - 3 * ((a + b) / 4 - a * b) := by linarith
    have q2 : 0 ≤ 1/4 - 3 * ((c + d) / 4 - c * d) := by linarith
    have := mul_le_mul p1 p2 q2 hab0
    nlinarith [mul_nonneg e1 e2]

end CoordBoundaries.Throughput

namespace CoordBoundaries.Throughput
namespace ConfigSol
variable {I : Instance} {P : Partition I.T} {K : ℕ} (s : ConfigSol I P K)

theorem y_nonneg' (j : Fin I.n) (k : Fin P.len) : 0 ≤ s.y j k :=
  Finset.sum_nonneg fun C _ => s.x_nonneg k C

theorem yN_nonneg' (j : Fin I.n) (t : ℕ) : 0 ≤ s.yN j t := by
  unfold yN; split_ifs
  · exact s.y_nonneg' j _
  · exact le_refl 0

theorem yj_le_one' (j : Fin I.n) : s.yj j ≤ 1 := s.job_le j

theorem yN_add_yN_le (j : Fin I.n) (t₁ t₂ : ℕ) (h : t₁ ≠ t₂) : s.yN j t₁ + s.yN j t₂ ≤ s.yj j := by
  unfold yN yj
  by_cases h1 : t₁ < P.len <;> by_cases h2 : t₂ < P.len <;> simp only [h1, h2, dite_true, dite_false]
  · have hne : (⟨t₁, h1⟩ : Fin P.len) ≠ ⟨t₂, h2⟩ := fun e => h (congrArg Fin.val e)
    rw [← Finset.sum_pair hne]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => s.y_nonneg' j k)
  · simp only [add_zero]
    exact Finset.single_le_sum (fun k _ => s.y_nonneg' j k) (Finset.mem_univ _)
  · simp only [zero_add]
    exact Finset.single_le_sum (fun k _ => s.y_nonneg' j k) (Finset.mem_univ _)
  · simp only [add_zero]; exact Finset.sum_nonneg fun k _ => s.y_nonneg' j k

end ConfigSol
end CoordBoundaries.Throughput

open CoordBoundaries.Throughput in
theorem solution {I : Instance} (hI : I.Valid) {P : Partition I.T} {K : ℕ}
    (s : ConfigSol I P K)
    (j k : Fin I.n) (hj : s.IsGood j) (hk : s.IsGood k) :
    1 / 16 - 3 / 4 * (s.e j + s.e k) ≤ (s.a j * s.b j) * (s.a k * s.b k) := by
  have hj2 := s.yN_add_yN_le j _ _ hj.1
  have hk2 := s.yN_add_yN_le k _ _ hk.1
  have := s.yj_le_one' j; have := s.yj_le_one' k
  unfold ConfigSol.e
  exact l34_aux _ _ _ _ hj.2.1 hj.2.2 (by unfold ConfigSol.a ConfigSol.b; linarith)
    hk.2.1 hk.2.2 (by unfold ConfigSol.a ConfigSol.b; linarith)
