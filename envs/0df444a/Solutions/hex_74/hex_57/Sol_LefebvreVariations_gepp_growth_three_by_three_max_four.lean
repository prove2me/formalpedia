-- Prove2me | solution 1 for LefebvreVariations.gepp_growth_three_by_three_max_four
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-01T21:10:51.449361+00:00
-- url     : https://prove2.me/submissions/c8de259b-4409-4356-a020-3ebc7598e58c

import Definitions.hex_33.hex_eb.Def_GEPPGrowth_Main_Process


open GEPPGrowth.Main

lemma gepp_le_maxEntry {n : ℕ} (A : Mat n) (a b : Fin n) : |A a b| ≤ maxEntry A := by
  unfold maxEntry
  have h : ‖A a b‖₊ ≤ (Finset.univ : Finset (Fin n × Fin n)).sup (fun ij => ‖A ij.1 ij.2‖₊) :=
    Finset.le_sup (f := fun ij : Fin n × Fin n => ‖A ij.1 ij.2‖₊) (Finset.mem_univ (a, b))
  have h2 : ((‖A a b‖₊ : NNReal) : ℝ) ≤ _ := NNReal.coe_le_coe.mpr h
  simpa [Real.norm_eq_abs] using h2

lemma gepp_maxEntry_le {n : ℕ} (A : Mat n) (c : ℝ) (hc : 0 ≤ c) (h : ∀ a b, |A a b| ≤ c) :
    maxEntry A ≤ c := by
  unfold maxEntry
  have : (Finset.univ : Finset (Fin n × Fin n)).sup (fun ij => ‖A ij.1 ij.2‖₊) ≤ ⟨c, hc⟩ := by
    apply Finset.sup_le
    intro ij _
    apply NNReal.coe_le_coe.mp
    change ((‖A ij.1 ij.2‖₊ : NNReal) : ℝ) ≤ c
    simpa [Real.norm_eq_abs] using h ij.1 ij.2
  exact_mod_cast this

lemma gepp_maxEntry_nonneg {n : ℕ} (A : Mat n) : 0 ≤ maxEntry A := by
  unfold maxEntry; exact NNReal.coe_nonneg _

lemma gepp_rowPivot_aux {n : ℕ} (A : Mat n) (k : Fin n) (l : List (Fin n)) (b : Fin n)
    (hb : k ≤ b) :
    let r := l.foldl (fun b j =>
      if k ≤ j ∧ (|A b k| < |A j k| ∨ (|A b k| = |A j k| ∧ j < b)) then j else b) b
    k ≤ r ∧ |A b k| ≤ |A r k| ∧ ∀ j ∈ l, k ≤ j → |A j k| ≤ |A r k| := by
  induction l generalizing b with
  | nil => simp [hb]
  | cons x l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    split_ifs with h
    · obtain ⟨h1, h2, h3⟩ := ih x h.1
      refine ⟨h1, ?_, ?_⟩
      · rcases h.2 with h' | h'
        · linarith
        · linarith [h'.1]
      · rintro j (rfl | hj) hkj
        · exact h2
        · exact h3 j hj hkj
    · obtain ⟨h1, h2, h3⟩ := ih b hb
      refine ⟨h1, h2, ?_⟩
      rintro j (rfl | hj) hkj
      · push Not at h
        have := h hkj
        exact le_trans this.1 h2
      · exact h3 j hj hkj

lemma gepp_rowPivot_spec {n : ℕ} (A : Mat n) (k : Fin n) :
    k ≤ rowPivot A k ∧ ∀ j, k ≤ j → |A j k| ≤ |A (rowPivot A k) k| := by
  obtain ⟨h1, -, h3⟩ := gepp_rowPivot_aux A k (List.finRange n) k le_rfl
  exact ⟨h1, fun j hj => h3 j (List.mem_finRange j) hj⟩

lemma gepp_step_bound {n : ℕ} (s : RunState n) (k i : Fin n) (M : ℝ)
    (hM : ∀ a b, |s.matrix a b| ≤ M) (hi : k ≤ i) (hp : ∀ j, k ≤ j → |s.matrix j k| ≤ |s.matrix i k|) :
    ∀ a b, |(stepAt s k i).matrix a b| ≤ 2 * M := by
  intro a b
  simp only [stepAt, Matrix.submatrix_apply, id]
  set B := s.matrix
  have hl : |(if k < a then B (Equiv.swap k i a) k / B (Equiv.swap k i k) k else 0)| ≤ 1 := by
    split_ifs with hka
    · rw [Equiv.swap_apply_left, abs_div]
      have hge : k ≤ Equiv.swap k i a := by
        rcases eq_or_ne a i with rfl | hai
        · rw [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt hka) hai]; exact hka.le
      have := hp _ hge
      rcases eq_or_lt_of_le (abs_nonneg (B i k)) with h0 | hpos
      · rw [← h0]; simp
      · exact div_le_one_of_le₀ this hpos.le
    · simp
  have hd : |(if k ≤ b then B (Equiv.swap k i k) b else 0)| ≤ M := by
    split_ifs
    · exact hM _ _
    · simpa using le_trans (abs_nonneg _) (hM a b)
  calc _ ≤ |B (Equiv.swap k i a) b| + |(if k < a then B (Equiv.swap k i a) k / B (Equiv.swap k i k) k else 0) * (if k ≤ b then B (Equiv.swap k i k) b else 0)| := abs_sub _ _
    _ ≤ M + 1 * M := by
        rw [abs_mul]
        gcongr
        exact hM _ _
    _ = 2 * M := by ring

lemma gepp_step_last (s : RunState 3) (i : Fin 3) (M : ℝ) (hM : ∀ a b, |s.matrix a b| ≤ M) :
    ∀ a b, |(stepAt s 2 i).matrix a b| ≤ M := by
  intro a b
  have : ¬ (2 : Fin 3) < a := by omega
  simp only [stepAt, Matrix.submatrix_apply, id, this, if_false, zero_mul, sub_zero]
  exact hM _ _

lemma gepp_bound (A : Mat 3) : ∀ a b, |(run A 3).matrix a b| ≤ 4 * maxEntry A := by
  set M := maxEntry A
  have h0 : ∀ a b, |(run A 0).matrix a b| ≤ M := fun a b => gepp_le_maxEntry A a b
  have h1 : ∀ a b, |(run A 1).matrix a b| ≤ 2 * M := by
    have e : run A 1 = stepAt (run A 0) 0 (rowPivot (run A 0).matrix 0) := by
      simp [run]
    rw [e]
    obtain ⟨p1, p2⟩ := gepp_rowPivot_spec (run A 0).matrix 0
    exact gepp_step_bound _ _ _ M h0 p1 p2
  have h2 : ∀ a b, |(run A 2).matrix a b| ≤ 4 * M := by
    have e : run A 2 = stepAt (run A 1) 1 (rowPivot (run A 1).matrix 1) := by
      rw [run]; simp
    rw [e]
    obtain ⟨p1, p2⟩ := gepp_rowPivot_spec (run A 1).matrix 1
    have := gepp_step_bound _ _ _ (2 * M) h1 p1 p2
    intro a b; linarith [this a b]
  have e : run A 3 = stepAt (run A 2) 2 (rowPivot (run A 2).matrix 2) := by
    rw [run]; simp
  rw [e]
  exact gepp_step_last _ _ _ h2

lemma gepp_part1 (A : Mat 3) : growth A ≤ 4 := by
  unfold growth
  have hU : maxEntry (upper A) ≤ 4 * maxEntry A := by
    apply gepp_maxEntry_le _ _ (by linarith [gepp_maxEntry_nonneg A])
    intro a b
    unfold upper
    split_ifs
    · exact gepp_bound A a b
    · simp; linarith [gepp_maxEntry_nonneg A]
  rcases eq_or_lt_of_le (gepp_maxEntry_nonneg A) with h | h
  · rw [← h]; simp
  · rw [div_le_iff₀ h]; linarith

lemma gepp_pivot0 : rowPivot (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 0 = 0 := by
  unfold rowPivot
  simp [List.finRange_succ]

lemma gepp_run1 : (run (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 1).matrix =
    !![1, 0, 1; 0, 1, 2; 0, -1, 2] := by
  have e : run (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 1 =
      stepAt (run (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 0) 0
        (rowPivot (run (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 0).matrix 0) := by
    simp [run]
  rw [e]
  simp only [run]
  rw [gepp_pivot0]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [stepAt] <;> norm_num

lemma gepp_pivot1 : rowPivot (!![1, 0, 1; 0, 1, 2; 0, -1, 2] : Mat 3) 1 = 1 := by
  unfold rowPivot
  simp [List.finRange_succ]

lemma gepp_run2 : (run (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 2).matrix =
    !![1, 0, 1; 0, 1, 2; 0, 0, 4] := by
  have e : run (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 2 =
      stepAt (run (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 1) 1
        (rowPivot (run (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 1).matrix 1) := by
    rw [run]; simp
  rw [e, gepp_run1, gepp_pivot1]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [stepAt, gepp_run1] <;> norm_num

lemma gepp_pivot2 : rowPivot (!![1, 0, 1; 0, 1, 2; 0, 0, 4] : Mat 3) 2 = 2 := by
  unfold rowPivot
  simp [List.finRange_succ]

lemma gepp_run3 : (run (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 3).matrix =
    !![1, 0, 1; 0, 1, 2; 0, 0, 4] := by
  have e : run (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 3 =
      stepAt (run (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 2) 2
        (rowPivot (run (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 2).matrix 2) := by
    rw [run]; simp
  rw [e, gepp_run2, gepp_pivot2]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [stepAt, gepp_run2]

lemma gepp_part2 : growth (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) = 4 := by
  have hU : upper (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) = !![1, 0, 1; 0, 1, 2; 0, 0, 4] := by
    ext a b
    unfold upper
    rw [gepp_run3]
    fin_cases a <;> fin_cases b <;> simp
  have h1 : maxEntry (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) = 1 := by
    apply le_antisymm
    · apply gepp_maxEntry_le _ _ zero_le_one
      intro a b
      fin_cases a <;> fin_cases b <;> simp
    · simpa using gepp_le_maxEntry (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) 0 0
  have h4 : maxEntry (!![1, 0, 1; 0, 1, 2; 0, 0, 4] : Mat 3) = 4 := by
    apply le_antisymm
    · apply gepp_maxEntry_le _ _ (by norm_num)
      intro a b
      fin_cases a <;> fin_cases b <;> simp <;> norm_num
    · simpa using gepp_le_maxEntry (!![1, 0, 1; 0, 1, 2; 0, 0, 4] : Mat 3) 2 2
  unfold growth
  rw [hU, h1, h4]
  norm_num

theorem solution :
    (∀ A : Mat 3, growth A ≤ 4) ∧
      growth (!![1, 0, 1; -1, 1, 1; -1, -1, 1] : Mat 3) = 4 := by
  exact ⟨gepp_part1, gepp_part2⟩
