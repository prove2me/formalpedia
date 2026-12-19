-- Prove2me | solution 1 for ProperEqExtensive.Sec3.partX_vertex_pm1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:16:07.687417+00:00
-- url     : https://prove2.me/submissions/5b0dbcb3-8541-48c1-a553-5a7daee1a6d3

import Mathlib
import Definitions.hex_c3.hex_60.Def_ProperEqExtensive_Poly

namespace ProperEqExtensive.Sec3

open ProperEqExtensive

theorem partX_vertex_pm1' {d : ℕ} (w : Fin d → ℤ) (s : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) (ht : s 0 = 0) (hw : wz w s < 1) :
    ∀ i : Fin d, s i.succ = 1 ∨ s i.succ = -1 := by
  intro i
  have hmem := hs.1
  obtain ⟨_, _, hbox, _⟩ := hmem
  have hbi : |s i.succ| ≤ 1 := by have := hbox i; rw [ht] at this; linarith
  by_contra hne
  push Not at hne
  have hlt : |s i.succ| < 1 := by
    rcases lt_or_eq_of_le hbi with h | h
    · exact h
    · exfalso
      rcases abs_eq (zero_le_one) |>.1 h with h' | h'
      · exact hne.1 h'
      · exact hne.2 h'
  set η : ℝ := min (1 - |s i.succ|) ((1 - wz w s) / (|(w i : ℝ)| + 1)) with hη
  have hA : 0 < 1 - |s i.succ| := by linarith
  have hB : 0 < (1 - wz w s) / (|(w i : ℝ)| + 1) := by
    apply div_pos <;> [linarith; positivity]
  have hηpos : 0 < η := lt_min hA hB
  have hη1 : η ≤ 1 - |s i.succ| := min_le_left _ _
  have hη2 : η ≤ (1 - wz w s) / (|(w i : ℝ)| + 1) := min_le_right _ _
  have hwη : |(w i : ℝ)| * η < 1 - wz w s := by
    have h1 : (|(w i : ℝ)| + 1) * η ≤ 1 - wz w s := by
      rw [le_div_iff₀ (by positivity)] at hη2; linarith
    nlinarith [abs_nonneg (w i : ℝ)]
  set e : Fin (d + 1) → ℝ := Pi.single i.succ 1 with he
  have hwz : ∀ c : ℝ, wz w (s + c • e) = wz w s + (w i : ℝ) * c := by
    intro c
    unfold wz
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, he, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_apply, Fin.succ_inj, hj]
    · simp
  have hin : ∀ c : ℝ, |c| ≤ η → s + c • e ∈ partX w := by
    intro c hc
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [he, ht, Pi.single_apply, (Fin.succ_ne_zero i).symm]
    · simp [he, ht, Pi.single_apply, (Fin.succ_ne_zero i).symm]
    · intro j
      have h0 : (s + c • e) 0 = 0 := by
        simp [he, ht, Pi.single_apply, (Fin.succ_ne_zero i).symm]
      rw [h0]
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.smul_apply, he, Pi.single_eq_same, smul_eq_mul, mul_one]
        have := abs_add_le (s j.succ) c
        linarith
      · have : (s + c • e) j.succ = s j.succ := by
          simp [he, Pi.single_apply, Fin.succ_inj, hj]
        rw [this]
        have := hbox j; rw [ht] at this; linarith
    · rw [hwz]
      have h0 : (s + c • e) 0 = 0 := by
        simp [he, ht, Pi.single_apply, (Fin.succ_ne_zero i).symm]
      rw [h0]
      have : |(w i : ℝ) * c| ≤ |(w i : ℝ)| * η := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      have := le_abs_self ((w i : ℝ) * c)
      linarith
  have hp := hin η (by rw [abs_of_pos hηpos])
  have hm := hin (-η) (by rw [abs_neg, abs_of_pos hηpos])
  have hseg : s ∈ openSegment ℝ (s + η • e) (s + (-η) • e) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have := ((mem_extremePoints.1 hs).2 _ hp _ hm hseg).1
  have h2 := congrFun this i.succ
  simp [he] at h2
  linarith

end ProperEqExtensive.Sec3

open ProperEqExtensive in
theorem solution {d : ℕ} (w : Fin d → ℤ) (s : Fin (d + 1) → ℝ)
    (hs : s ∈ Set.extremePoints ℝ (partX w)) (ht : s 0 = 0) (hw : wz w s < 1) :
    ∀ i : Fin d, s i.succ = 1 ∨ s i.succ = -1 :=
  ProperEqExtensive.Sec3.partX_vertex_pm1' w s hs ht hw
