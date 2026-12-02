-- Prove2me | solution 1 for LefebvreVariations.rate_monotonic_three_tasks
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-01T16:51:17.275787+00:00
-- url     : https://prove2.me/submissions/1ef39cd1-f23e-490d-968f-01805fbff9bc

import Mathlib

set_option autoImplicit false

section RMHelpers

private def workDone {n : ℕ} (σ : ℕ → Option (Fin n)) (i : Fin n) (t : ℕ) : ℕ :=
  ((Finset.range t).filter (fun s => σ s = some i)).card

private def relBefore {n : ℕ} (C T : Fin n → ℕ) (i : Fin n) (t : ℕ) : ℕ :=
  C i * ((Finset.range t).filter (fun k => k * T i < t)).card

private lemma relBefore_succ {n : ℕ} (C T : Fin n → ℕ) (i : Fin n) (t : ℕ) :
    relBefore C T i (t + 1) = C i * ((Finset.range (t + 1)).filter (fun k => k * T i ≤ t)).card := by
  dsimp [relBefore]; congr 2; ext k; simp

private lemma relBefore_mono {n : ℕ} (C T : Fin n → ℕ) (i : Fin n) {a b : ℕ} (hab : a ≤ b) :
    relBefore C T i a ≤ relBefore C T i b := by
  dsimp [relBefore]
  refine Nat.mul_le_mul_left _ (Finset.card_le_card fun k hk => ?_)
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨by omega, by omega⟩

private lemma workDone_succ {n : ℕ} (σ : ℕ → Option (Fin n)) (i : Fin n) (t : ℕ) :
    workDone σ i (t + 1) = workDone σ i t + if σ t = some i then 1 else 0 := by
  dsimp [workDone]
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private lemma workDone_mono {n : ℕ} (σ : ℕ → Option (Fin n)) (i : Fin n) {a b : ℕ} (hab : a ≤ b) :
    workDone σ i a ≤ workDone σ i b := by
  dsimp [workDone]
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))

private lemma workDone_le_relBefore {n : ℕ} (C T : Fin n → ℕ) (σ : ℕ → Option (Fin n))
    (hσ : ∀ (t : ℕ) (i : Fin n), σ t = some i ↔
      (workDone σ i t < relBefore C T i (t + 1)) ∧
      ∀ j : Fin n, (T j < T i ∨ (T j = T i ∧ j < i)) →
        relBefore C T j (t + 1) ≤ workDone σ j t)
    (i : Fin n) (t : ℕ) :
    workDone σ i t ≤ relBefore C T i t := by
  induction t with
  | zero => simp [workDone, relBefore]
  | succ t ih =>
    rw [workDone_succ]
    split_ifs with h
    · have hlt := ((hσ t i).mp h).1
      omega
    · rw [add_zero]
      exact ih.trans (relBefore_mono C T i (Nat.le_succ t))

private lemma relBefore_diff_le {n : ℕ} (C T : Fin n → ℕ) (hT : ∀ i, 1 ≤ T i) (i : Fin n) (a L : ℕ) :
    relBefore C T i (a + L) - relBefore C T i a ≤ C i * ((L + T i - 1) / T i) := by
  dsimp [relBefore]
  rw [← Nat.mul_sub]
  refine Nat.mul_le_mul_left (C i) ?_
  set s1 := (Finset.range a).filter (fun k => k * T i < a)
  set s2 := (Finset.range (a + L)).filter (fun k => k * T i < a + L)
  have hsub : s1 ⊆ s2 := fun k hk => by
    simp only [s1, s2, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨by omega, by omega⟩
  rw [← Finset.card_sdiff_of_subset hsub]
  have hTpos : 0 < T i := hT i
  by_cases hempty : (s2 \ s1).Nonempty
  · set m₀ := (s2 \ s1).min' hempty
    have hm₀_mem : m₀ ∈ s2 \ s1 := Finset.min'_mem _ _
    have hm₀_ge : a ≤ m₀ * T i := by
      simp only [Finset.mem_sdiff, s1, s2, Finset.mem_filter, Finset.mem_range] at hm₀_mem
      by_contra hlt; push Not at hlt
      have hm₀_lt : m₀ < a := lt_of_le_of_lt (Nat.le_mul_of_pos_right m₀ hTpos) hlt
      exact hm₀_mem.2 ⟨hm₀_lt, hlt⟩
    have hcard : (s2 \ s1).card ≤ (Finset.range ((L + T i - 1) / T i)).card := by
      refine Finset.card_le_card_of_injOn (fun k => k - m₀) ?_ ?_
      · intro k hk
        have hkm : m₀ ≤ k := Finset.min'_le _ k hk
        have hm_mul : m₀ * T i ≤ k * T i := Nat.mul_le_mul_right (T i) hkm
        simp only [Finset.mem_coe, Finset.mem_sdiff, s2, Finset.mem_filter, Finset.mem_range] at hk
        have hkm_lt : k * T i < a + L := hk.1.2
        have hdiff : (k - m₀) * T i < L := by rw [Nat.sub_mul]; omega
        simp only [Finset.mem_coe, Finset.mem_range]
        exact (Nat.lt_div_iff_mul_lt hTpos).mpr (by omega)
      · intro k₁ hk₁ k₂ hk₂ heq
        dsimp only at heq
        have h1 : m₀ ≤ k₁ := Finset.min'_le _ k₁ hk₁
        have h2 : m₀ ≤ k₂ := Finset.min'_le _ k₂ hk₂
        omega
    simpa using hcard
  · rw [Finset.not_nonempty_iff_eq_empty.mp hempty]; simp

private lemma relBefore_ge_jobs {n : ℕ} (C T : Fin n → ℕ) (hT : ∀ i, 1 ≤ T i) (i : Fin n) (k t : ℕ)
    (ht : k * T i < t) :
    (k + 1) * C i ≤ relBefore C T i t := by
  dsimp [relBefore]
  rw [mul_comm (k + 1)]
  refine Nat.mul_le_mul_left _ ?_
  have hsub : Finset.range (k + 1) ⊆ (Finset.range t).filter (fun m => m * T i < t) := by
    intro m hm
    simp only [Finset.mem_range, Finset.mem_filter] at hm ⊢
    have hTpos : 1 ≤ T i := hT i
    have hm_mul : m * T i ≤ k * T i := Nat.mul_le_mul_right _ (by omega)
    have hm_lt : m < t := lt_of_le_of_lt (Nat.le_mul_of_pos_right m hTpos) (lt_of_le_of_lt hm_mul ht)
    exact ⟨hm_lt, lt_of_le_of_lt hm_mul ht⟩
  simpa using Finset.card_le_card hsub

private lemma liu_layland_hyperbolic {n : ℕ} (hn : 0 < n) (C T : Fin n → ℕ)
    (hC : ∀ i, 1 ≤ C i) (hCT : ∀ i, C i ≤ T i)
    (hU : ∑ i, (C i : ℝ) / (T i : ℝ) ≤ (n : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) - 1))
    (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (perm : Fin n ≃ Fin n)
    (hsort : ∀ a b : Fin n, a < b → T (perm a) ≤ T (perm b)) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ T (perm ⟨m - 1, by omega⟩) ∧
      ∑ j : Fin m, C (perm ⟨j.val, by omega⟩) * ((t + T (perm ⟨j.val, by omega⟩) - 1) / T (perm ⟨j.val, by omega⟩)) ≤ t := by
  have hTpos : ∀ i, 1 ≤ T i := fun i => (hC i).trans (hCT i)
  set Tmax : ℕ := T (perm ⟨m - 1, by omega⟩)
  let q : Fin m → ℕ := fun j => Tmax / T (perm ⟨j.val, by omega⟩)
  let T' : Fin m → ℕ := fun j => q j * T (perm ⟨j.val, by omega⟩)
  let C' : Fin m → ℕ := fun j => q j * C (perm ⟨j.val, by omega⟩)
  have hq_pos : ∀ j : Fin m, 1 ≤ q j := fun j => by
    have hle : T (perm ⟨j.val, by omega⟩) ≤ Tmax := by
      rcases eq_or_lt_of_le (show j.val ≤ m - 1 by omega) with heq | hlt
      · have : (⟨j.val, by omega⟩ : Fin n) = ⟨m - 1, by omega⟩ := Fin.ext heq
        rw [this]
      · exact hsort ⟨j.val, by omega⟩ ⟨m - 1, by omega⟩ hlt
    exact Nat.div_pos hle (hTpos _)
  have hT'_le : ∀ j : Fin m, T' j ≤ Tmax := fun j => Nat.div_mul_le_self Tmax _
  have hT'_gt : ∀ j : Fin m, Tmax < 2 * T' j := fun j => by
    have h1 : Tmax < (q j + 1) * T (perm ⟨j.val, by omega⟩) := by
      rw [add_mul, one_mul, mul_comm (q j)]
      exact Nat.lt_mul_div_succ Tmax (hTpos _)
    have h2 : q j + 1 ≤ 2 * q j := by have := hq_pos j; omega
    calc Tmax < (q j + 1) * T (perm ⟨j.val, by omega⟩) := h1
      _ ≤ (2 * q j) * T (perm ⟨j.val, by omega⟩) := Nat.mul_le_mul_right _ h2
      _ = 2 * T' j := by dsimp [T']; ring
  have hT'_pos : ∀ j : Fin m, 1 ≤ T' j := fun j => Nat.mul_pos (hq_pos j) (hTpos _)
  have hC'_pos : ∀ j : Fin m, 1 ≤ C' j := fun j => Nat.mul_pos (hq_pos j) (hC _)
  let p2 : Fin m ≃ Fin m := Tuple.sort T'
  have hp2_mono : Monotone (T' ∘ p2) := Tuple.monotone_sort T'
  by_contra hnone
  push Not at hnone
  have hfail : ∀ r : Fin m, T' (p2 r) < ∑ j : Fin m, (if j < r then 2 else 1) * C' (p2 j) := by
    intro r
    have htr_pos : 1 ≤ T' (p2 r) := hT'_pos (p2 r)
    have htr_le : T' (p2 r) ≤ Tmax := hT'_le (p2 r)
    have hlt := hnone (T' (p2 r)) htr_pos htr_le
    calc T' (p2 r) < ∑ j : Fin m, C (perm ⟨j.val, by omega⟩) *
            ((T' (p2 r) + T (perm ⟨j.val, by omega⟩) - 1) / T (perm ⟨j.val, by omega⟩)) := hlt
      _ = ∑ j : Fin m, C (perm ⟨(p2 j).val, by omega⟩) *
            ((T' (p2 r) + T (perm ⟨(p2 j).val, by omega⟩) - 1) / T (perm ⟨(p2 j).val, by omega⟩)) :=
          (Equiv.sum_comp p2 _).symm
      _ ≤ ∑ j : Fin m, (if j < r then 2 else 1) * C' (p2 j) := by
          refine Finset.sum_le_sum fun j _ => ?_
          set t0 := T (perm ⟨(p2 j).val, by omega⟩)
          set q0 := q (p2 j)
          have ht0 : 0 < t0 := hTpos _
          split_ifs with hjr
          · have hle2 : T' (p2 r) ≤ 2 * (q0 * t0) := (hT'_le (p2 r)).trans (hT'_gt (p2 j)).le
            have hassoc : t0 * (2 * q0) = 2 * (q0 * t0) := by ring
            have hceil : (T' (p2 r) + t0 - 1) / t0 ≤ 2 * q0 :=
              (Nat.div_le_iff_le_mul_add_pred ht0).mpr (by omega)
            calc C (perm ⟨(p2 j).val, by omega⟩) * ((T' (p2 r) + t0 - 1) / t0)
                ≤ C (perm ⟨(p2 j).val, by omega⟩) * (2 * q0) := Nat.mul_le_mul_left _ hceil
              _ = 2 * C' (p2 j) := by dsimp [C', q0]; ring
          · have hle1 : T' (p2 r) ≤ q0 * t0 := hp2_mono (le_of_not_gt hjr)
            have hcomm : t0 * q0 = q0 * t0 := mul_comm _ _
            have hceil : (T' (p2 r) + t0 - 1) / t0 ≤ q0 :=
              (Nat.div_le_iff_le_mul_add_pred ht0).mpr (by omega)
            calc C (perm ⟨(p2 j).val, by omega⟩) * ((T' (p2 r) + t0 - 1) / t0)
                ≤ C (perm ⟨(p2 j).val, by omega⟩) * q0 := Nat.mul_le_mul_left _ hceil
              _ = 1 * C' (p2 j) := by dsimp [C', q0]; ring
  set S : ℝ := ∑ j : Fin m, (C' (p2 j) : ℝ)
  have hS_pos : 0 < S := Finset.sum_pos (fun j _ => by exact_mod_cast hC'_pos (p2 j))
    ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let A : ℕ → ℝ := fun r => ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.val < r), (C' (p2 j) : ℝ)
  have hA0 : A 0 = 0 := by simp [A]
  have hAm : A m = S := by
    dsimp [A, S]
    congr 1; ext j; simp
  have hA_step : ∀ r : Fin m, A (r.val + 1) = A r.val + (C' (p2 r) : ℝ) := fun r => by
    dsimp [A]
    have hsplit : (Finset.univ.filter fun j : Fin m => j.val < r.val + 1) =
        insert r (Finset.univ.filter fun j : Fin m => j.val < r.val) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
  have hstep_gt : ∀ r : Fin m, (S + A (r.val + 1)) / (S + A r.val) <
      1 + (C' (p2 r) : ℝ) / (T' (p2 r) : ℝ) := fun r => by
    have hAr_nn : 0 ≤ A r.val := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hTr_pos : (0 : ℝ) < (T' (p2 r) : ℝ) := by exact_mod_cast hT'_pos (p2 r)
    have hCr_pos : (0 : ℝ) < (C' (p2 r) : ℝ) := by exact_mod_cast hC'_pos (p2 r)
    have hTr_lt : (T' (p2 r) : ℝ) < S + A r.val := by
      have hnat : T' (p2 r) < (∑ j : Fin m, C' (p2 j)) +
          ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.val < r.val), C' (p2 j) := by
        have hrw : (∑ j : Fin m, (if j < r then 2 else 1) * C' (p2 j)) =
            (∑ j : Fin m, C' (p2 j)) +
            ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.val < r.val), C' (p2 j) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => j.val < r.val)]
          have h1 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r.val), (if j < r then 2 else 1) * C' (p2 j) =
              2 * ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < r.val), C' (p2 j) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj => ?_
            simp only [Finset.mem_filter] at hj; simp [show j < r from hj.2]
          have h2 : ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val < r.val), (if j < r then 2 else 1) * C' (p2 j) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin m => ¬ j.val < r.val), C' (p2 j) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [Finset.mem_filter] at hj; simp [show ¬ j < r from hj.2]
          rw [h1, h2]
          have htot := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => j.val < r.val) (fun j => C' (p2 j))).symm
          omega
        exact hrw ▸ hfail r
      have hcast : ((T' (p2 r) : ℕ) : ℝ) < (((∑ j : Fin m, C' (p2 j)) +
          ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.val < r.val), C' (p2 j) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast
      exact hcast
    rw [hA_step r]
    have hSA_pos : 0 < S + A r.val := by linarith
    have hdiv : (C' (p2 r) : ℝ) / (S + A r.val) < (C' (p2 r) : ℝ) / (T' (p2 r) : ℝ) :=
      div_lt_div_of_pos_left hCr_pos hTr_pos hTr_lt
    have hfrac : (S + A r.val + (C' (p2 r) : ℝ)) / (S + A r.val) = 1 + (C' (p2 r) : ℝ) / (S + A r.val) := by
      field_simp [hSA_pos.ne']
    rw [← add_assoc]
    linarith
  have hprod_tele : ∏ r : Fin m, ((S + A (r.val + 1)) / (S + A r.val)) = 2 := by
    rw [Fin.prod_univ_eq_prod_range (fun k => (S + A (k + 1)) / (S + A k)) m]
    have hgen : ∀ k : ℕ, ∏ r ∈ Finset.range k, ((S + A (r + 1)) / (S + A r)) = (S + A k) / (S + A 0) := by
      intro k; induction k with
      | zero => simp [hA0, div_self hS_pos.ne']
      | succ k ih =>
        rw [Finset.prod_range_succ, ih]
        have hAk_pos : 0 < S + A k := by
          have : 0 ≤ A k := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
          linarith
        field_simp [hS_pos.ne', hAk_pos.ne']
    rw [hgen m, hAm, hA0, add_zero]
    field_simp [hS_pos.ne']; ring
  have hprod_gt : 2 < ∏ j : Fin m, (1 + (C (perm ⟨j.val, by omega⟩) : ℝ) / (T (perm ⟨j.val, by omega⟩) : ℝ)) := by
    have hEq : ∏ j : Fin m, (1 + (C (perm ⟨j.val, by omega⟩) : ℝ) / (T (perm ⟨j.val, by omega⟩) : ℝ)) =
        ∏ r : Fin m, (1 + (C' (p2 r) : ℝ) / (T' (p2 r) : ℝ)) := by
      rw [← Equiv.prod_comp p2]
      refine Finset.prod_congr rfl fun j _ => ?_
      dsimp [C', T']
      have hq0 : (q (p2 j) : ℝ) ≠ 0 := by have := hq_pos (p2 j); positivity
      have ht0 : (T (perm ⟨(p2 j).val, by omega⟩) : ℝ) ≠ 0 := by have := hTpos (perm ⟨(p2 j).val, by omega⟩); positivity
      push_cast; field_simp [hq0, ht0]
    rw [hEq, ← hprod_tele]
    exact Finset.prod_lt_prod_of_nonempty (fun r _ => by
      have : 0 ≤ A r.val := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : 0 ≤ A (r.val + 1) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      positivity) (fun r _ => hstep_gt r) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hprod_n : 2 < ∏ i : Fin n, (1 + (C i : ℝ) / (T i : ℝ)) := by
    rw [← Equiv.prod_comp perm]
    have hsplit : (Finset.univ : Finset (Fin n)) =
        (Finset.univ.filter fun a : Fin n => a.val < m) ∪ (Finset.univ.filter fun a : Fin n => ¬ a.val < m) := by
      ext a; simp; omega
    rw [hsplit, Finset.prod_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    have hge1 : 1 ≤ ∏ a ∈ Finset.univ.filter (fun a : Fin n => ¬ a.val < m), (1 + (C (perm a) : ℝ) / (T (perm a) : ℝ)) :=
      Finset.one_le_prod fun a _ => by
        have hdiv : 0 ≤ (C (perm a) : ℝ) / (T (perm a) : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith
    have hmatch : ∏ j : Fin m, (1 + (C (perm ⟨j.val, by omega⟩) : ℝ) / (T (perm ⟨j.val, by omega⟩) : ℝ)) =
        ∏ a ∈ Finset.univ.filter (fun a : Fin n => a.val < m), (1 + (C (perm a) : ℝ) / (T (perm a) : ℝ)) := by
      refine Finset.prod_bij (fun (j : Fin m) _ => (⟨j.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro j _; simp [j.isLt]
      · intro j₁ _ j₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
      · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨⟨a.val, ha⟩, Finset.mem_univ _, rfl⟩
      · intro j _; rfl
    nlinarith
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ : Fin n => (1 : ℝ) / (n : ℝ))
    (fun i : Fin n => 1 + (C i : ℝ) / (T i : ℝ))
    (fun _ _ => by positivity)
    (by simp [hn.ne'])
    (fun i _ => by positivity)
  have hsum_le : ∑ i : Fin n, ((1 : ℝ) / (n : ℝ)) * (1 + (C i : ℝ) / (T i : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith [hU] : (n : ℝ) + ∑ i : Fin n, (C i : ℝ) / (T i : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ))) (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
    have hsimp : (1 / (n : ℝ)) * ((n : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ))) = (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    linarith
  have hpow_le : (∏ i : Fin n, (1 + (C i : ℝ) / (T i : ℝ))) ^ ((1 : ℝ) / (n : ℝ)) ≤ (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) := by
    rw [← Real.finsetProd_rpow Finset.univ _ (fun i _ => by positivity)]
    exact hamgm.trans hsum_le
  have h2lt : (2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) < (∏ i : Fin n, (1 + (C i : ℝ) / (T i : ℝ))) ^ ((1 : ℝ) / (n : ℝ)) :=
    Real.rpow_lt_rpow (by norm_num) hprod_n (by positivity)
  linarith

private lemma rm_deadlines_of_response_point {n : ℕ} (C T : Fin n → ℕ)
    (hC : ∀ i, 1 ≤ C i) (hCT : ∀ i, C i ≤ T i)
    (σ : ℕ → Option (Fin n))
    (hσ : ∀ (t : ℕ) (i : Fin n), σ t = some i ↔
      (workDone σ i t < relBefore C T i (t + 1)) ∧
      ∀ j : Fin n, (T j < T i ∨ (T j = T i ∧ j < i)) →
        relBefore C T j (t + 1) ≤ workDone σ j t)
    (perm : Fin n ≃ Fin n)
    (hprio : ∀ a b : Fin n, a < b ↔ (T (perm a) < T (perm b) ∨ (T (perm a) = T (perm b) ∧ perm a < perm b)))
    (r : Fin n) (tstar : ℕ) (ht1 : 1 ≤ tstar) (ht2 : tstar ≤ T (perm r))
    (hresp : ∑ j : Fin (r.val + 1), C (perm ⟨j.val, by omega⟩) *
      ((tstar + T (perm ⟨j.val, by omega⟩) - 1) / T (perm ⟨j.val, by omega⟩)) ≤ tstar)
    (k : ℕ) :
    (k + 1) * C (perm r) ≤ workDone σ (perm r) ((k + 1) * T (perm r)) := by
  have hTpos : ∀ i, 1 ≤ T i := fun i => (hC i).trans (hCT i)
  have hr_lt : r.val < n := r.isLt
  by_contra hmiss
  push Not at hmiss
  set I : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => perm.symm j ≤ r)
  set cleanSet : Finset ℕ := (Finset.range (k * T (perm r) + 1)).filter (fun a => ∀ j ∈ I, workDone σ j a = relBefore C T j a)
  have h0_mem : 0 ∈ cleanSet := by
    simp only [cleanSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, fun j _ => by simp [workDone, relBefore]⟩
  set a : ℕ := cleanSet.max' ⟨0, h0_mem⟩
  have ha_mem : a ∈ cleanSet := Finset.max'_mem _ _
  have ha_le : a ≤ k * T (perm r) := by
    have := (Finset.mem_filter.mp ha_mem).1
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp this)
  have ha_clean : ∀ j ∈ I, workDone σ j a = relBefore C T j a := (Finset.mem_filter.mp ha_mem).2
  have hbusy : ∀ s : ℕ, a ≤ s → s < (k + 1) * T (perm r) → ∃ j ∈ I, σ s = some j := by
    intro s has hslt
    by_contra hnone
    push Not at hnone
    have hdone_s : ∀ j ∈ I, relBefore C T j (s + 1) ≤ workDone σ j s := by
      intro j hj
      by_contra hpend
      push Not at hpend
      set pendI : Finset (Fin n) := Finset.univ.filter (fun p : Fin n => p ≤ r ∧ workDone σ (perm p) s < relBefore C T (perm p) (s + 1))
      have hne : pendI.Nonempty := ⟨perm.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2, by simpa using hpend⟩⟩
      set p0 := pendI.min' hne
      have hp0_mem := Finset.mem_filter.mp (Finset.min'_mem pendI hne)
      have hrun : σ s = some (perm p0) := by
        rw [hσ s (perm p0)]
        refine ⟨hp0_mem.2.2, fun u hu => ?_⟩
        have hlt_p0 : perm.symm u < p0 := (hprio (perm.symm u) p0).mpr (by simpa using hu)
        by_contra hlt_u
        push Not at hlt_u
        have hu_in : perm.symm u ∈ pendI := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, le_trans hlt_p0.le hp0_mem.2.1, by simpa using hlt_u⟩
        exact absurd (Finset.min'_le pendI _ hu_in) (not_le_of_gt hlt_p0)
      exact hnone (perm p0) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hp0_mem.2.1⟩) hrun
    have hclean_s1 : ∀ j ∈ I, workDone σ j (s + 1) = relBefore C T j (s + 1) := fun j hj => by
      have hle := workDone_le_relBefore C T σ hσ j (s + 1)
      have hge : relBefore C T j (s + 1) ≤ workDone σ j (s + 1) :=
        (hdone_s j hj).trans (workDone_mono σ j (Nat.le_succ s))
      omega
    by_cases hs_le : s + 1 ≤ k * T (perm r)
    · have hs1_mem : s + 1 ∈ cleanSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hclean_s1⟩
      have := Finset.le_max' cleanSet (s + 1) hs1_mem
      omega
    · have hr_in : perm r ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
      have hkt_lt : k * T (perm r) < s + 1 := Nat.lt_of_not_le hs_le
      have hrel := relBefore_ge_jobs C T hTpos (perm r) k (s + 1) hkt_lt
      have hwd : workDone σ (perm r) (s + 1) ≤ workDone σ (perm r) ((k + 1) * T (perm r)) :=
        workDone_mono σ (perm r) hslt
      have hcl := hclean_s1 (perm r) hr_in
      omega
  set b : ℕ := a + tstar
  have hb_le : b ≤ (k + 1) * T (perm r) := by dsimp [b]; rw [add_mul, one_mul]; omega
  have hab : a ≤ b := Nat.le_add_right a tstar
  have hsum_work : ∑ j ∈ I, (workDone σ j b - workDone σ j a) = tstar := by
    have hdiff_j : ∀ j ∈ I, workDone σ j b - workDone σ j a =
        ((Finset.Ico a b).filter (fun s => σ s = some j)).card := fun j _ => by
      dsimp [workDone]
      have hsub : (Finset.range a).filter (fun s => σ s = some j) ⊆
          (Finset.range b).filter (fun s => σ s = some j) :=
        Finset.filter_subset_filter _ (Finset.range_mono hab)
      rw [← Finset.card_sdiff_of_subset hsub]
      congr 1; ext s
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨hsb, hσs⟩, hnot⟩
        exact ⟨⟨by_contra fun hlt => hnot ⟨by omega, hσs⟩, hsb⟩, hσs⟩
      · rintro ⟨⟨has, hsb⟩, hσs⟩
        exact ⟨⟨hsb, hσs⟩, fun h => by omega⟩
    rw [Finset.sum_congr rfl hdiff_j, ← Finset.card_biUnion]
    · have hcov : I.biUnion (fun j => (Finset.Ico a b).filter (fun s => σ s = some j)) = Finset.Ico a b := by
        ext s
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Ico]
        constructor
        · rintro ⟨_, _, hs, _⟩; exact hs
        · intro hs
          obtain ⟨j, hj, hσs⟩ := hbusy s hs.1 (by omega)
          exact ⟨j, hj, hs, hσs⟩
      rw [hcov, Nat.card_Ico]; omega
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun s h1 h2 => by
        have e1 := (Finset.mem_filter.mp h1).2
        have e2 := (Finset.mem_filter.mp h2).2
        exact hne (Option.some.inj (e1.symm.trans e2))
  have hterm_le : ∀ j ∈ I, workDone σ j b - workDone σ j a ≤
      relBefore C T j b - relBefore C T j a := fun j hj => by
    rw [ha_clean j hj]
    exact Nat.sub_le_sub_right (workDone_le_relBefore C T σ hσ j b) _
  have hsum_rel : ∑ j ∈ I, (relBefore C T j b - relBefore C T j a) ≤ tstar := by
    calc ∑ j ∈ I, (relBefore C T j b - relBefore C T j a)
        ≤ ∑ j ∈ I, C j * ((tstar + T j - 1) / T j) :=
          Finset.sum_le_sum fun j _ => relBefore_diff_le C T hTpos j a tstar
      _ = ∑ j : Fin (r.val + 1), C (perm ⟨j.val, by omega⟩) *
            ((tstar + T (perm ⟨j.val, by omega⟩) - 1) / T (perm ⟨j.val, by omega⟩)) := by
          symm
          refine Finset.sum_bij (fun (j : Fin (r.val + 1)) _ => perm ⟨j.val, by have := j.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro j _
            have hj := j.isLt
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
            exact Fin.le_def.mpr (by dsimp only; omega)
          · intro j₁ _ j₂ _ heq
            exact Fin.ext (by simpa using congrArg Fin.val (perm.injective heq))
          · intro u hu
            simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hu
            refine ⟨⟨(perm.symm u).val, Nat.lt_succ_of_le hu⟩, Finset.mem_univ _, ?_⟩
            simp
          · intro j _; rfl
      _ ≤ tstar := hresp
  have hall_eq : ∀ j ∈ I, workDone σ j b = relBefore C T j b := by
    have hsum_eq : ∑ j ∈ I, (workDone σ j b - workDone σ j a) = ∑ j ∈ I, (relBefore C T j b - relBefore C T j a) := by
      have hle := Finset.sum_le_sum hterm_le
      omega
    have hsub_eq := (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq
    intro j hj
    have h1 := hsub_eq j hj
    have h2 := ha_clean j hj
    have h3 := workDone_mono σ j hab
    have h4 := relBefore_mono C T j hab
    omega
  by_cases hb_k : b ≤ k * T (perm r)
  · have hb_mem : b ∈ cleanSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hall_eq⟩
    have := Finset.le_max' cleanSet b hb_mem
    omega
  · have hr_in : perm r ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
    have hrel := relBefore_ge_jobs C T hTpos (perm r) k b (Nat.lt_of_not_le hb_k)
    have hwd := workDone_mono σ (perm r) hb_le
    have hcl := hall_eq (perm r) hr_in
    omega

private lemma rate_monotonic_general {n : ℕ} (hn : 0 < n) (C T : Fin n → ℕ)
    (hC : ∀ i, 1 ≤ C i) (hCT : ∀ i, C i ≤ T i)
    (hU : ∑ i, (C i : ℝ) / (T i : ℝ) ≤ (n : ℝ) * ((2 : ℝ) ^ ((1 : ℝ) / (n : ℝ)) - 1))
    (σ : ℕ → Option (Fin n))
    (hσ : ∀ (t : ℕ) (i : Fin n), σ t = some i ↔
      (((Finset.range t).filter (fun s => σ s = some i)).card <
          C i * ((Finset.range (t + 1)).filter (fun k => k * T i ≤ t)).card) ∧
      ∀ j : Fin n, (T j < T i ∨ (T j = T i ∧ j < i)) →
        C j * ((Finset.range (t + 1)).filter (fun k => k * T j ≤ t)).card ≤
          ((Finset.range t).filter (fun s => σ s = some j)).card)
    (i : Fin n) (k : ℕ) :
    (k + 1) * C i ≤
      ((Finset.range ((k + 1) * T i)).filter (fun s => σ s = some i)).card := by
  let key : Fin n → ℕ := fun u => T u * n + u.val
  have hkey_lt : ∀ u v : Fin n, key u < key v ↔ (T u < T v ∨ (T u = T v ∧ u < v)) := fun u v => by
    have hu := u.isLt; have hv := v.isLt
    dsimp [key]
    rcases lt_trichotomy (T u) (T v) with hlt | heq | hgt
    · have : T u * n + n ≤ T v * n := by
        calc T u * n + n = (T u + 1) * n := by ring
          _ ≤ T v * n := Nat.mul_le_mul_right n hlt
      constructor <;> intro _
      · exact Or.inl hlt
      · omega
    · constructor <;> intro h
      · exact Or.inr ⟨heq, Fin.lt_def.mpr (by rw [heq] at h; omega)⟩
      · rcases h with h | ⟨_, h⟩
        · exact absurd heq h.ne
        · rw [heq]; exact Nat.add_lt_add_left (Fin.lt_def.mp h) _
    · have : T v * n + n ≤ T u * n := by
        calc T v * n + n = (T v + 1) * n := by ring
          _ ≤ T u * n := Nat.mul_le_mul_right n hgt
      constructor <;> intro h
      · omega
      · rcases h with h | ⟨h, _⟩
        · exact absurd h hgt.asymm
        · exact absurd h hgt.ne'
  have hkey_inj : Function.Injective key := fun u v heq => by
    by_contra hne
    have hlt : ∀ x y : Fin n, x < y → key x ≠ key y := fun x y hxy => by
      rcases lt_trichotomy (T x) (T y) with h1 | h1 | h1
      · exact ((hkey_lt x y).mpr (Or.inl h1)).ne
      · exact ((hkey_lt x y).mpr (Or.inr ⟨h1, hxy⟩)).ne
      · exact ((hkey_lt y x).mpr (Or.inl h1)).ne.symm
    rcases lt_or_gt_of_ne hne with h | h
    · exact hlt u v h heq
    · exact hlt v u h heq.symm
  let perm : Fin n ≃ Fin n := Tuple.sort key
  have hstrict : StrictMono (key ∘ perm) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hkey_inj.comp perm.injective)
  have hprio : ∀ a b : Fin n, a < b ↔ (T (perm a) < T (perm b) ∨ (T (perm a) = T (perm b) ∧ perm a < perm b)) :=
    fun a b => (hstrict.lt_iff_lt).symm.trans (hkey_lt (perm a) (perm b))
  have hsort : ∀ a b : Fin n, a < b → T (perm a) ≤ T (perm b) := fun a b hab => by
    rcases (hprio a b).mp hab with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  set r : Fin n := perm.symm i
  have hr_eq : perm r = i := perm.apply_symm_apply i
  obtain ⟨tstar, ht1, ht2, hresp⟩ :=
    liu_layland_hyperbolic hn C T hC hCT hU (r.val + 1) (Nat.succ_pos _) r.isLt perm hsort
  have ht2' : tstar ≤ T (perm r) := by simpa using ht2
  have hresp' : ∑ j : Fin (r.val + 1), C (perm ⟨j.val, by omega⟩) *
      ((tstar + T (perm ⟨j.val, by omega⟩) - 1) / T (perm ⟨j.val, by omega⟩)) ≤ tstar := by
    simpa using hresp
  have hσ' : ∀ (t : ℕ) (u : Fin n), σ t = some u ↔
      (workDone σ u t < relBefore C T u (t + 1)) ∧
      ∀ j : Fin n, (T j < T u ∨ (T j = T u ∧ j < u)) →
        relBefore C T j (t + 1) ≤ workDone σ j t := by
    intro t u
    simpa [workDone, ← relBefore_succ] using hσ t u
  have hfin := rm_deadlines_of_response_point C T hC hCT σ hσ' perm hprio r tstar ht1 ht2' hresp' k
  rw [hr_eq] at hfin
  exact hfin

end RMHelpers

theorem solution (C T : Fin 3 → ℕ)
    (hC : ∀ i, 1 ≤ C i) (hCT : ∀ i, C i ≤ T i)
    (hU : ∑ i, (C i : ℝ) / (T i : ℝ) ≤ 3 * ((2 : ℝ) ^ ((1 : ℝ) / 3) - 1))
    (σ : ℕ → Option (Fin 3))
    (hσ : ∀ (t : ℕ) (i : Fin 3), σ t = some i ↔
      (((Finset.range t).filter (fun s => σ s = some i)).card <
          C i * ((Finset.range (t + 1)).filter (fun k => k * T i ≤ t)).card) ∧
      ∀ j : Fin 3, (T j < T i ∨ (T j = T i ∧ j < i)) →
        C j * ((Finset.range (t + 1)).filter (fun k => k * T j ≤ t)).card ≤
          ((Finset.range t).filter (fun s => σ s = some j)).card)
    (i : Fin 3) (k : ℕ) :
    (k + 1) * C i ≤
      ((Finset.range ((k + 1) * T i)).filter (fun s => σ s = some i)).card :=
  rate_monotonic_general (by decide : 0 < 3) C T hC hCT (by norm_num; exact hU) σ hσ i k
