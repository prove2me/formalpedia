-- Prove2me | solution 1 for IntervalExplore.KT1.Supplement.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T10:44:37.698091+00:00
-- url     : https://prove2.me/submissions/4b38091a-1a95-4d62-a1ae-d7c5ed506912

import Definitions.hex_61.hex_e1.Def_IntervalExplore_KT1_Supplement_Model


open IntervalExplore.KT1.Supplement

theorem lemma11_mono_m (n : ℝ) (hn : 3 ≤ n) :
    StrictMonoOn (fun m : ℝ => lemma11F m n) (Set.Ici n) := by
  intro a ha b hb hab
  simp only [Set.mem_Ici] at ha hb
  have hn0 : 0 < n := by linarith
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hlan : Real.log n ≤ Real.log a := Real.log_le_log hn0 ha
  have hlab : Real.log a < Real.log b := Real.log_lt_log ha0 hab
  have hda : 0 < 1 + Real.log a - Real.log n := by linarith
  have hdb : 0 < 1 + Real.log b - Real.log n := by linarith
  have hq : Real.log (b / a) < b / a - 1 :=
    Real.log_lt_sub_one_of_pos (div_pos hb0 ha0) (by
      intro h; rw [div_eq_one_iff_eq ha0.ne'] at h; linarith)
  rw [Real.log_div hb0.ne' ha0.ne'] at hq
  have key : a * (Real.log b - Real.log a) < b - a := by
    have := mul_lt_mul_of_pos_left hq ha0
    rwa [mul_sub a (b / a) 1, mul_div_cancel₀ _ ha0.ne', mul_one] at this
  have key2 : a * (1 + Real.log b - Real.log n) < b * (1 + Real.log a - Real.log n) := by
    nlinarith
  show a * Real.log n / (1 + Real.log a - Real.log n) <
    b * Real.log n / (1 + Real.log b - Real.log n)
  rw [div_lt_div_iff₀ hda hdb]
  nlinarith

theorem lemma11_mono_n (m : ℝ) :
    StrictMonoOn (fun n : ℝ => lemma11F m n) (Set.Icc 3 m) := by
  intro a ha b hb hab
  obtain ⟨ha3, ham⟩ := ha
  obtain ⟨hb3, hbm⟩ := hb
  have ha0 : 0 < a := by linarith
  have hm0 : 0 < m := by linarith
  have hloga : 0 < Real.log a := Real.log_pos (by linarith)
  have hlab : Real.log a < Real.log b := Real.log_lt_log ha0 hab
  have hlbm : Real.log b ≤ Real.log m := Real.log_le_log (by linarith) hbm
  have hda : 0 < 1 + Real.log m - Real.log a := by linarith
  have hdb : 0 < 1 + Real.log m - Real.log b := by linarith
  show m * Real.log a / (1 + Real.log m - Real.log a) <
    m * Real.log b / (1 + Real.log m - Real.log b)
  rw [div_lt_div_iff₀ hda hdb]
  have h1 : m * Real.log a < m * Real.log b := mul_lt_mul_of_pos_left hlab hm0
  have h2 : 1 + Real.log m - Real.log b ≤ 1 + Real.log m - Real.log a := by linarith
  calc m * Real.log a * (1 + Real.log m - Real.log b)
      ≤ m * Real.log a * (1 + Real.log m - Real.log a) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ < m * Real.log b * (1 + Real.log m - Real.log a) :=
        mul_lt_mul_of_pos_right h1 hda

theorem solution :
    (∀ n : ℝ, 3 ≤ n → StrictMonoOn (fun m : ℝ => lemma11F m n) (Set.Ici n)) ∧
    (∀ m : ℝ, StrictMonoOn (fun n : ℝ => lemma11F m n) (Set.Icc 3 m)) :=
  ⟨lemma11_mono_m, lemma11_mono_n⟩
