-- Prove2me | solution 1 for OnlineSelfishLB.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:09:40.927881+00:00
-- url     : https://prove2.me/submissions/6cee4463-7889-425d-ae1b-d5bf3c55f18a

import Mathlib
import Definitions.hex_fd.hex_6f.Def_OnlineSelfishLB_Model
import Definitions.hex_27.hex_e4.Def_OnlineSelfishLB_SpeedSizeFeasible

open OnlineSelfishLB Finset

/-- Sum over outcomes of a product of per-job factors factorizes. -/
theorem l8_sum_prod {m n : ℕ} (f : Fin n → Fin m → ℝ) :
    ∑ ω : Fin n → Fin m, ∏ j, f j (ω j) = ∏ j, ∑ i, f j i := by
  rw [Finset.prod_univ_sum]; simp [Fintype.piFinset_univ]

theorem l8_roundProb_nonneg {m n : ℕ} {x : Fin m → Fin n → ℝ} (hx : IsFracAlloc x)
    (ω : Fin n → Fin m) : 0 ≤ roundProb x ω :=
  Finset.prod_nonneg (fun j _ => hx.1 _ _)

theorem l8_roundProb_sum {m n : ℕ} {x : Fin m → Fin n → ℝ} (hx : IsFracAlloc x) :
    ∑ ω, roundProb x ω = 1 := by
  unfold roundProb
  rw [l8_sum_prod (fun j i => x i j)]
  simp [hx.2]

theorem l8_le_makespan {m : ℕ} (C : Fin m → ℝ) (i : Fin m) : C i ≤ makespan C :=
  le_ciSup (Finite.bddAbove_range C) i

theorem l8_makespan_le {m : ℕ} (hm : 0 < m) (C : Fin m → ℝ) (B : ℝ) (h : ∀ i, C i ≤ B) :
    makespan C ≤ B := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact ciSup_le h

/-- Total size is at most the makespan of any schedule times the total speed. -/
theorem l8_sum_le_makespan {m n : ℕ} (s : Fin m → ℝ) (p : Fin n → ℝ) (hs : ∀ i, 0 < s i)
    (A : Fin n → Fin m) : ∑ j, p j ≤ makespan (completion s p A) * ∑ i, s i := by
  have hpart : ∑ j, p j = ∑ i, load p A i := by
    unfold load
    rw [← Finset.sum_fiberwise (s := univ) (g := A) (f := p)]
  rw [hpart, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := l8_le_makespan (completion s p A) i
  have e : completion s p A i = load p A i / s i := rfl
  rw [e, div_le_iff₀ (hs i)] at h
  linarith

theorem l8_opt_attained {m n : ℕ} (hm : 0 < m) (s : Fin m → ℝ) (p : Fin n → ℝ) :
    ∃ A : Fin n → Fin m, makespan (completion s p A) = optMakespan s p := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  exact exists_eq_ciInf_of_finite

theorem l8_sum_le_opt {m n : ℕ} (hm : 0 < m) (s : Fin m → ℝ) (p : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) : ∑ j, p j ≤ optMakespan s p * ∑ i, s i := by
  obtain ⟨A, hA⟩ := l8_opt_attained hm s p
  rw [← hA]; exact l8_sum_le_makespan s p hs A

theorem l8_opt_pos {m n : ℕ} (hm : 0 < m) (s : Fin m → ℝ) (p : Fin n → ℝ)
    (hs : ∀ i, 0 < s i) (hp : ∀ j, 0 < p j) (hn : 0 < n) : 0 < optMakespan s p := by
  obtain ⟨A, hA⟩ := l8_opt_attained hm s p
  rw [← hA]
  set j0 : Fin n := ⟨0, hn⟩
  have h := l8_le_makespan (completion s p A) (A j0)
  have hpos : 0 < completion s p A (A j0) := by
    unfold completion load
    apply div_pos _ (hs _)
    apply Finset.sum_pos (fun j _ => hp j)
    exact ⟨j0, by simp⟩
  linarith

theorem l8_sum_biUnion_le {ι α : Type*} [DecidableEq α] [DecidableEq ι] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

/-- `e^a ≤ 1 + 2a` on `[0, 1]`. -/
theorem l8_exp_le (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) : Real.exp a ≤ 1 + 2 * a := by
  have hc := convexOn_exp.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (0 : ℝ)) h0 (by linarith : 0 ≤ 1 - a)
    (by ring)
  simp only [smul_eq_mul, mul_one, mul_zero, add_zero, Real.exp_zero] at hc
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith

theorem solution :
    ∀ c : ℝ, 0 < c → ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧
      ∀ (m n : ℕ), 0 < m → ∀ (s : Fin m → ℝ) (p : Fin n → ℝ) (x : Fin m → Fin n → ℝ) (α : ℝ),
        (∀ i, 0 < s i) → (∀ j, 0 < p j) → IsFracAlloc x →
        SpeedSizeFeasible c s p x (optMakespan s p) →
        makespan (fracCompletion s p x) ≤ α * optMakespan s p →
          1 - 1 / (m : ℝ) ^ 2 ≤
              roundProbEvent x (fun ω => makespan (completion s p ω) ≤
                C * max (Real.logb 2 m + 1) α * optMakespan s p) ∧
            ∀ ω : Fin n → Fin m, 0 < roundProb x ω →
              makespan (completion s p ω) ≤ C' * (m : ℝ) ^ 2 * optMakespan s p := by
  intro c hc
  refine ⟨2 + 3 * c, c, by positivity, hc, ?_⟩
  intro m n hm s p x α hs hp hx hssf hα
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set OPT := optMakespan s p with hOPT
  -- positivity of all factors of a positive-probability outcome
  have hfac : ∀ ω : Fin n → Fin m, 0 < roundProb x ω → ∀ j, 0 < x (ω j) j := by
    intro ω hω j
    rcases lt_or_eq_of_le (hx.1 (ω j) j) with h | h
    · exact h
    · exfalso
      have : roundProb x ω = 0 := by
        unfold roundProb
        exact Finset.prod_eq_zero (Finset.mem_univ j) h.symm
      linarith
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hms : ∀ ω : Fin 0 → Fin m, makespan (completion s p ω) = 0 := by
      intro ω
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      unfold makespan completion load
      simp
    have hopt : OPT = 0 := by
      rw [hOPT]; unfold optMakespan
      simp only [hms]
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      exact ciInf_const
    refine ⟨?_, ?_⟩
    · have : roundProbEvent x (fun ω => makespan (completion s p ω) ≤
          (2 + 3 * c) * max (Real.logb 2 m + 1) α * OPT) = 1 := by
        unfold roundProbEvent
        rw [Finset.filter_true_of_mem]
        · exact l8_roundProb_sum hx
        · intro ω _; rw [hms ω, hopt]; simp
      rw [this]
      have : 0 ≤ 1 / (m : ℝ) ^ 2 := by positivity
      linarith
    · intro ω _; rw [hms ω, hopt]; simp
  -- from now on `n > 0`
  have hOPTpos : 0 < OPT := l8_opt_pos hm s p hs hp hn
  set U := c * OPT with hU
  have hUpos : 0 < U := mul_pos hc hOPTpos
  set M := max (Real.logb 2 m + 1) α with hM
  have hαM : α ≤ M := le_max_right _ _
  have hlogM : Real.logb 2 m + 1 ≤ M := le_max_left _ _
  have hlog0 : 0 ≤ Real.logb 2 m := by
    apply Real.logb_nonneg (by norm_num)
    exact_mod_cast hm
  have hlnle : Real.log m ≤ Real.logb 2 m + 1 := by
    have h2 : Real.log m = Real.logb 2 m * Real.log 2 := by
      rw [Real.logb, div_mul_cancel₀]
      exact ne_of_gt (Real.log_pos (by norm_num))
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [h2]; nlinarith
  -- the threshold
  set t := 2 * α / c + 3 * Real.log m with ht
  -- per-machine tail bound
  have tail : ∀ i : Fin m,
      ∑ ω ∈ univ.filter (fun ω : Fin n → Fin m => U * t < completion s p ω i), roundProb x ω
        ≤ 1 / (m : ℝ) ^ 3 := by
    intro i
    set a : Fin n → ℝ := fun j => p j / (s i * U) with ha
    set Z : (Fin n → Fin m) → ℝ := fun ω => ∑ j, if ω j = i then a j else 0 with hZ
    have hcomp : ∀ ω, completion s p ω i = U * Z ω := by
      intro ω
      unfold completion load
      simp only [Z, a]
      rw [Finset.sum_filter, Finset.mul_sum, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      split_ifs
      · field_simp
      · simp
    -- moment generating function
    have hmgf : ∑ ω, roundProb x ω * Real.exp (Z ω) =
        ∏ j, (1 + x i j * (Real.exp (a j) - 1)) := by
      have e1 : ∀ ω : Fin n → Fin m, roundProb x ω * Real.exp (Z ω) =
          ∏ j, (x (ω j) j * Real.exp (if ω j = i then a j else 0)) := by
        intro ω
        unfold roundProb
        simp only [Z]
        rw [Real.exp_sum, ← Finset.prod_mul_distrib]
      simp_rw [e1]
      rw [l8_sum_prod (fun j k => x k j * Real.exp (if k = i then a j else 0))]
      apply Finset.prod_congr rfl
      intro j _
      have : ∑ k, x k j * Real.exp (if k = i then a j else 0) =
          ∑ k, x k j + x i j * (Real.exp (a j) - 1) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have : ∑ k ∈ univ.erase i, x k j * Real.exp (if k = i then a j else 0) =
            ∑ k ∈ univ.erase i, x k j := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [if_neg (Finset.ne_of_mem_erase hk)]; simp
        rw [this]; simp; ring
      rw [this, hx.2 j]
    have hmu : ∑ j, x i j * a j ≤ α / c := by
      have hfr : (∑ j, x i j * p j) / s i ≤ α * OPT :=
        le_trans (l8_le_makespan (fracCompletion s p x) i) hα
      have e : ∑ j, x i j * a j = (∑ j, x i j * p j) / s i / U := by
        simp only [a]
        rw [div_div, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [e, div_le_iff₀ hUpos]
      calc (∑ j, x i j * p j) / s i ≤ α * OPT := hfr
        _ = α / c * U := by simp only [U]; field_simp
    have hbound : ∏ j, (1 + x i j * (Real.exp (a j) - 1)) ≤ Real.exp (2 * (α / c)) := by
      calc ∏ j, (1 + x i j * (Real.exp (a j) - 1)) ≤ ∏ j, Real.exp (2 * (x i j * a j)) := by
            apply Finset.prod_le_prod
            · intro j _
              have : 0 ≤ Real.exp (a j) - 1 := by
                have : 0 ≤ a j := by
                  simp only [a]; exact div_nonneg (hp j).le (mul_pos (hs i) hUpos).le
                linarith [Real.add_one_le_exp (a j)]
              have := hx.1 i j
              positivity
            · intro j _
              rcases lt_or_eq_of_le (hx.1 i j) with hxp | hxz
              · have hpj := (hssf i j hxp).1
                have ha0 : 0 ≤ a j := by
                  simp only [a]; exact div_nonneg (hp j).le (mul_pos (hs i) hUpos).le
                have ha1 : a j ≤ 1 := by
                  simp only [a]
                  rw [div_le_one (mul_pos (hs i) hUpos)]
                  simp only [U]; nlinarith
                have h1 := l8_exp_le (a j) ha0 ha1
                have h2 := Real.add_one_le_exp (2 * (x i j * a j))
                nlinarith [hx.1 i j]
              · rw [← hxz]; simp
        _ = Real.exp (2 * ∑ j, x i j * a j) := by
            rw [← Real.exp_sum, Finset.mul_sum]
        _ ≤ Real.exp (2 * (α / c)) := by
            apply Real.exp_le_exp.mpr; linarith
    -- Markov
    calc ∑ ω ∈ univ.filter (fun ω : Fin n → Fin m => U * t < completion s p ω i), roundProb x ω
        ≤ ∑ ω ∈ univ.filter (fun ω : Fin n → Fin m => U * t < completion s p ω i),
            roundProb x ω * Real.exp (Z ω - t) := by
          apply Finset.sum_le_sum
          intro ω hω
          simp only [Finset.mem_filter] at hω
          rw [hcomp ω] at hω
          have : t < Z ω := lt_of_mul_lt_mul_left hω.2 hUpos.le
          have : 1 ≤ Real.exp (Z ω - t) := Real.one_le_exp (by linarith)
          have := l8_roundProb_nonneg hx ω
          nlinarith
      _ ≤ ∑ ω, roundProb x ω * Real.exp (Z ω - t) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro ω _ _
          exact mul_nonneg (l8_roundProb_nonneg hx ω) (Real.exp_pos _).le
      _ = Real.exp (-t) * ∑ ω, roundProb x ω * Real.exp (Z ω) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro ω _
          rw [sub_eq_add_neg, Real.exp_add]; ring
      _ ≤ Real.exp (-t) * Real.exp (2 * (α / c)) := by
          rw [hmgf]
          exact mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
      _ = 1 / (m : ℝ) ^ 3 := by
          rw [← Real.exp_add]
          have : -t + 2 * (α / c) = -(3 * Real.log m) := by simp only [t]; ring
          rw [this, Real.exp_neg, ← Real.log_rpow hmr, Real.exp_log (by positivity)]
          simp
  refine ⟨?_, ?_⟩
  · -- union bound
    have hbad : univ.filter (fun ω : Fin n → Fin m =>
          ¬ makespan (completion s p ω) ≤ (2 + 3 * c) * M * OPT) ⊆
        univ.biUnion (fun i => univ.filter
          (fun ω : Fin n → Fin m => U * t < completion s p ω i)) := by
      intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      by_contra hcon
      push Not at hcon
      apply hω
      apply l8_makespan_le hm
      intro i
      calc completion s p ω i ≤ U * t := hcon i
        _ = 2 * α * OPT + 3 * c * Real.log m * OPT := by
            simp only [U, t]; field_simp
        _ ≤ (2 + 3 * c) * M * OPT := by
            have h1 : 2 * α * OPT ≤ 2 * M * OPT := by nlinarith
            have h2 : 3 * c * Real.log m * OPT ≤ 3 * c * M * OPT := by
              have : Real.log m ≤ M := le_trans hlnle hlogM
              have : 0 ≤ 3 * c * OPT := by positivity
              nlinarith
            nlinarith
    have hsplit := Finset.sum_filter_add_sum_filter_not univ
      (fun ω : Fin n → Fin m => makespan (completion s p ω) ≤ (2 + 3 * c) * M * OPT)
      (roundProb x)
    rw [l8_roundProb_sum hx] at hsplit
    have hbadle : ∑ ω ∈ univ.filter (fun ω : Fin n → Fin m =>
          ¬ makespan (completion s p ω) ≤ (2 + 3 * c) * M * OPT), roundProb x ω
        ≤ 1 / (m : ℝ) ^ 2 := by
      calc _ ≤ ∑ ω ∈ univ.biUnion (fun i => univ.filter
            (fun ω : Fin n → Fin m => U * t < completion s p ω i)), roundProb x ω :=
            Finset.sum_le_sum_of_subset_of_nonneg hbad (fun ω _ _ => l8_roundProb_nonneg hx ω)
        _ ≤ ∑ i, ∑ ω ∈ univ.filter (fun ω : Fin n → Fin m => U * t < completion s p ω i),
              roundProb x ω :=
            l8_sum_biUnion_le _ _ _ (fun ω => l8_roundProb_nonneg hx ω)
        _ ≤ ∑ _i : Fin m, 1 / (m : ℝ) ^ 3 := Finset.sum_le_sum (fun i _ => tail i)
        _ = 1 / (m : ℝ) ^ 2 := by
            simp; field_simp
    unfold roundProbEvent
    linarith
  · -- worst case
    intro ω hω
    have hpos := hfac ω hω
    set smax := ⨆ i', s i' with hsmax
    have hsmaxpos : 0 < smax := by
      have := l8_le_makespan s ⟨0, hm⟩
      exact lt_of_lt_of_le (hs _) this
    have hsumle : ∑ j, p j ≤ OPT * (m * smax) := by
      have h1 := l8_sum_le_opt hm s p hs
      have h2 : ∑ i, s i ≤ m * smax := by
        calc ∑ i, s i ≤ ∑ _i : Fin m, smax := Finset.sum_le_sum (fun i _ => l8_le_makespan s i)
          _ = m * smax := by simp
      calc ∑ j, p j ≤ OPT * ∑ i, s i := h1
        _ ≤ OPT * (m * smax) := mul_le_mul_of_nonneg_left h2 hOPTpos.le
    apply l8_makespan_le hm
    intro i
    unfold completion load
    by_cases hex : ∃ j, ω j = i
    · obtain ⟨j0, hj0⟩ := hex
      have hsi : smax / (c * m) ≤ s i := by
        have := (hssf (ω j0) j0 (hpos j0)).2
        rw [hj0] at this; exact this
      have hload : ∑ j ∈ univ.filter (fun j => ω j = i), p j ≤ ∑ j, p j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun j _ _ => (hp j).le)
      rw [div_le_iff₀ (hs i)]
      calc ∑ j ∈ univ.filter (fun j => ω j = i), p j ≤ ∑ j, p j := hload
        _ ≤ OPT * (m * smax) := hsumle
        _ = c * (m : ℝ) ^ 2 * OPT * (smax / (c * m)) := by field_simp
        _ ≤ c * (m : ℝ) ^ 2 * OPT * s i := by
            apply mul_le_mul_of_nonneg_left hsi; positivity
    · push Not at hex
      have : univ.filter (fun j => ω j = i) = ∅ := by
        ext j; simp [hex j]
      rw [this]; simp; positivity
