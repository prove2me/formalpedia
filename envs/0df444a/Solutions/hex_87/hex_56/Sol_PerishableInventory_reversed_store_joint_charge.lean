-- Prove2me | solution 1 for PerishableInventory.reversed_store_joint_charge
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:50:51.493308+00:00
-- url     : https://prove2.me/submissions/0a50af31-a635-4c54-a609-1bd0af2f2d59

import Mathlib
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Direct proof of `reversed_store_joint_charge` (inequality (B.3) in the proof of Lemma 2).
Step 1: first-window recursion for the packing (from `packing_recursion`), so that
`R_t = (s - Z_t - (R_{t+1} + ... + R_{t+m-1}))⁺` (`rsj_Q_first`, `rsj_R_in`).
Step 2: backward induction on the date: each `R_t` is affine near `s` on the right with slope
`M_t ∈ {0, 1}`, and marks are at least `m` dates apart (`rsj_marks`).
Step 3: the deduction scheme with `a_t = (R_t + (r - s) M_t - (r - Y_t)⁺)⁺` (`rsj_select`). -/

/-- Packing over the periods `a, ..., a + n - 1` at the constant target `σ`. -/
noncomputable def rsjQ (m : ℕ) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) : ℝ :=
  packing m n (fun i => d (a + i)) (fun _ => σ)

/-- Surplus of the window that starts at `a`. -/
noncomputable def rsjW (m : ℕ) (d : ℕ → ℝ) (σ : ℝ) (a : ℕ) : ℝ :=
  σ - ∑ j ∈ Finset.range m, d (a + j)

theorem rsj_Q_zero (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) (hn : n < m) :
    rsjQ m d σ a n = 0 :=
  (packing_recursion m hm _).1 _ n hn

theorem rsj_Q_last (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) (hn : m ≤ n) :
    rsjQ m d σ a n =
      max (rsjQ m d σ a (n - 1)) (rsjQ m d σ a (n - m) + rsjW m d σ (a + (n - m))) := by
  unfold rsjQ
  rw [(packing_recursion m hm _).2.1 _ n hn]
  congr 2
  unfold windowSurplus rsjW
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [add_assoc]

theorem rsj_max_id (A B C D x y : ℝ) :
    max (max A (B + x)) (max C (D + x) + y) = max (max A (C + y)) (max B (D + y) + x) := by
  have h1 : max C (D + x) + y = max (C + y) (D + y + x) := by
    rw [← max_add_add_right, add_right_comm]
  have h2 : max B (D + y) + x = max (B + x) (D + y + x) := by
    rw [← max_add_add_right]
  rw [h1, h2, max_max_max_comm]

/-- First-window recursion: either the first window is skipped or it is taken. -/
theorem rsj_Q_first (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) :
    ∀ n a, m ≤ n → rsjQ m d σ a n =
      max (rsjQ m d σ (a + 1) (n - 1)) (rsjQ m d σ (a + m) (n - m) + rsjW m d σ a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn
  have hz := rsj_Q_zero m hm d σ
  have hl := rsj_Q_last m hm d σ
  rw [hl a n hn]
  rcases Nat.lt_or_ge (n - 1) m with h1 | h1
  · have e : n - m = 0 := by omega
    rw [e, hz a (n - 1) h1, hz a 0 (by omega), hz (a + 1) (n - 1) h1, hz (a + m) 0 (by omega),
      add_zero]
  · rcases Nat.lt_or_ge (n - m) m with h2 | h2
    · rw [ih (n - 1) (by omega) a h1, hz a (n - m) h2, hz (a + m) (n - m) h2,
        hz (a + m) (n - 1 - m) (by omega), hl (a + 1) (n - 1) h1,
        hz (a + 1) (n - 1 - m) (by omega)]
      have e : a + 1 + (n - 1 - m) = a + (n - m) := by omega
      rw [e]
      simp only [zero_add]
      rw [max_right_comm]
    · rw [ih (n - 1) (by omega) a h1, ih (n - m) (by omega) a h2, hl (a + 1) (n - 1) h1,
        hl (a + m) (n - m) h2]
      have e1 : n - 1 - m = n - m - 1 := by omega
      have e2 : a + 1 + (n - 1 - m) = a + (n - m) := by omega
      have e3 : a + m + (n - m - m) = a + (n - m) := by omega
      rw [e2, e3, e1]
      exact rsj_max_id _ _ _ _ _ _

theorem rsj_telescope (f : ℕ → ℝ) (a k : ℕ) :
    ∑ j ∈ Finset.Ico a (a + k), (f j - f (j + 1)) = f a - f (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    ring

/-- `R_t(σ) = P_t(σ) - P_{t+1}(σ)` with `P_t` the packing over the periods `t, ..., L - 1`. -/
noncomputable def rsjR (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) : ℝ :=
  rsjQ m d σ t (L - t) - rsjQ m d σ (t + 1) (L - (t + 1))

theorem rsj_R_out (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (ht : L < t + m) (σ : ℝ) :
    rsjR m L d t σ = 0 := by
  unfold rsjR
  rw [rsj_Q_zero m hm d σ t (L - t) (by omega), rsj_Q_zero m hm d σ (t + 1) _ (by omega),
    sub_zero]

theorem rsj_R_in (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (ht : t + m ≤ L) (σ : ℝ) :
    rsjR m L d t σ = max 0 (σ - ∑ j ∈ Finset.range m, d (t + j) -
      ∑ j ∈ Finset.Ico (t + 1) (t + m), rsjR m L d j σ) := by
  have hT := rsj_telescope (fun j => rsjQ m d σ j (L - j)) (t + 1) (m - 1)
  have e1 : t + 1 + (m - 1) = t + m := by omega
  rw [e1] at hT
  unfold rsjR
  rw [hT, rsj_Q_first m hm d σ (L - t) t (by omega)]
  have e2 : L - t - 1 = L - (t + 1) := by omega
  have e3 : L - t - m = L - (t + m) := by omega
  rw [e2, e3, ← max_sub_sub_right, sub_self]
  unfold rsjW
  congr 1
  ring

theorem rsj_R_eq (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) :
    reversedFirstExpiry m (L - t) (fun i => d (t + i)) = rsjR m L d t := by
  funext σ
  unfold reversedFirstExpiry rsjR rsjQ
  have e : L - t - 1 = L - (t + 1) := by omega
  have e2 : (fun i => d (t + (i + 1))) = (fun i => d (t + 1 + i)) := by
    funext i; congr 1; omega
  rw [e, e2]

/-- Marks in values `{0, 1}` that are pairwise separated inside a finite set sum to `0` (all
zero) or to `1`. -/
theorem rsj_marks_sum (W : Finset ℕ) (M : ℕ → ℝ) (hM : ∀ j ∈ W, M j = 0 ∨ M j = 1)
    (hsep : ∀ j ∈ W, ∀ j' ∈ W, j < j' → M j = 1 → M j' = 0) :
    (∑ j ∈ W, M j = 0 ∧ ∀ j ∈ W, M j = 0) ∨ ∑ j ∈ W, M j = 1 := by
  by_cases hex : ∃ j ∈ W, M j = 1
  · right
    obtain ⟨j0, hj0, h1⟩ := hex
    rw [Finset.sum_eq_single_of_mem j0 hj0]
    · exact h1
    · intro j hj hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases hM j hj with h0 | h1'
        · exact h0
        · have := hsep j hj j0 hj0 hlt h1'
          rw [this] at h1
          norm_num at h1
      · exact hsep j0 hj0 j hj hgt h1
  · left
    push Not at hex
    have hall : ∀ j ∈ W, M j = 0 := fun j hj => (hM j hj).resolve_right (hex j hj)
    exact ⟨Finset.sum_eq_zero hall, hall⟩

/-- A function that is affine with slope `c` on a right neighbourhood of `s` has right
derivative `c` at `s`. -/
theorem rsj_deriv_eq (f : ℝ → ℝ) (s c : ℝ)
    (h : ∀ᶠ σ in 𝓝[≥] s, f σ = f s + c * (σ - s)) :
    derivWithin f (Set.Ici s) s = c := by
  have h1 : HasDerivWithinAt (fun σ => f s + c * (σ - s)) c (Set.Ici s) s := by
    have := (((hasDerivAt_id' s).sub_const s).const_mul c).const_add (f s)
    simpa using this.hasDerivWithinAt
  have h2 : HasDerivWithinAt f c (Set.Ici s) s :=
    h1.congr_of_eventuallyEq h (by simp)
  exact h2.derivWithin (uniqueDiffWithinAt_Ici s)

/-- Step 2 (marks), by backward induction on the date. -/
theorem rsj_marks (m L : ℕ) (hm : 1 ≤ m) (Rf : ℕ → ℝ → ℝ) (Zs : ℕ → ℝ) (s : ℝ)
    (M : ℕ → ℝ) (hMd : ∀ t, M t = derivWithin (Rf t) (Set.Ici s) s)
    (hout : ∀ t, L < t + m → ∀ σ, Rf t σ = 0)
    (hin : ∀ t, t + m ≤ L → ∀ σ,
      Rf t σ = max 0 (σ - Zs t - ∑ j ∈ Finset.Ico (t + 1) (t + m), Rf j σ)) :
    ∀ n t, L - t = n → (M t = 0 ∨ M t = 1) ∧
      (∀ᶠ σ in 𝓝[≥] s, Rf t σ = Rf t s + M t * (σ - s)) ∧
      (M t = 1 → 0 ≤ s - Zs t - ∑ j ∈ Finset.Ico (t + 1) (t + m), Rf j s ∧
        ∀ j, t < j → j < t + m → M j = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro t htn
  rcases Nat.lt_or_ge L (t + m) with ht | ht
  · -- no complete window starts at `t`
    have hz : Rf t = fun _ => 0 := funext (hout t ht)
    have hM0 : M t = 0 := by rw [hMd, hz]; simp
    refine ⟨Or.inl hM0, Eventually.of_forall (fun σ => ?_), fun h1 => ?_⟩
    · rw [hout t ht σ, hout t ht s, hM0]; ring
    · rw [hM0] at h1; norm_num at h1
  · set W := Finset.Ico (t + 1) (t + m) with hW
    have IH : ∀ j ∈ W, (M j = 0 ∨ M j = 1) ∧
        (∀ᶠ σ in 𝓝[≥] s, Rf j σ = Rf j s + M j * (σ - s)) ∧
        (M j = 1 → 0 ≤ s - Zs j - ∑ i ∈ Finset.Ico (j + 1) (j + m), Rf i s ∧
          ∀ j', j < j' → j' < j + m → M j' = 0) := by
      intro j hj
      rw [hW, Finset.mem_Ico] at hj
      exact ih (L - j) (by omega) j rfl
    have hsum := rsj_marks_sum W M (fun j hj => (IH j hj).1)
      (fun j hj j' hj' hlt h1 => ((IH j hj).2.2 h1).2 j' hlt
        (by rw [hW, Finset.mem_Ico] at hj hj'; omega))
    have hc01 : 0 ≤ 1 - ∑ j ∈ W, M j ∧ 1 - ∑ j ∈ W, M j ≤ 1 := by
      rcases hsum with h | h
      · rw [h.1]; norm_num
      · rw [h]; norm_num
    have hg : ∀ᶠ σ in 𝓝[≥] s, σ - Zs t - ∑ j ∈ W, Rf j σ =
        (s - Zs t - ∑ j ∈ W, Rf j s) + (1 - ∑ j ∈ W, M j) * (σ - s) := by
      have hall : ∀ᶠ σ in 𝓝[≥] s, ∀ j ∈ W, Rf j σ = Rf j s + M j * (σ - s) :=
        (Filter.eventually_all_finset W).2 (fun j hj => (IH j hj).2.1)
      filter_upwards [hall] with σ hσ
      rw [Finset.sum_congr rfl hσ, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    have hRt := hin t ht
    rcases le_or_gt 0 (s - Zs t - ∑ j ∈ W, Rf j s) with hg0 | hg0
    · -- the inner value is nonnegative: slope `1 - ∑ M_j`
      have hev : ∀ᶠ σ in 𝓝[≥] s, Rf t σ = Rf t s + (1 - ∑ j ∈ W, M j) * (σ - s) := by
        filter_upwards [hg, self_mem_nhdsWithin] with σ hσ hσs
        have hσs' : s ≤ σ := hσs
        have hpos : 0 ≤ (1 - ∑ j ∈ W, M j) * (σ - s) :=
          mul_nonneg hc01.1 (by linarith)
        rw [hRt σ, hRt s, hσ, max_eq_right hg0, max_eq_right (by linarith)]
      have hMt : M t = 1 - ∑ j ∈ W, M j := by
        rw [hMd]; exact rsj_deriv_eq (Rf t) s _ hev
      refine ⟨?_, ?_, ?_⟩
      · rcases hsum with h | h
        · right; rw [hMt, h.1]; ring
        · left; rw [hMt, h]; ring
      · rw [hMt]; exact hev
      · intro hM1
        refine ⟨hg0, fun j hj1 hj2 => ?_⟩
        rcases hsum with h | h
        · exact h.2 j (by rw [hW, Finset.mem_Ico]; omega)
        · rw [hMt, h] at hM1; norm_num at hM1
    · -- the inner value is negative: `R_t` vanishes near `s`
      have hev : ∀ᶠ σ in 𝓝[≥] s, Rf t σ = Rf t s + 0 * (σ - s) := by
        filter_upwards [hg, Ico_mem_nhdsGE
          (show s < s - (s - Zs t - ∑ j ∈ W, Rf j s) by linarith)] with σ hσ hσI
        obtain ⟨hσ1, hσ2⟩ := hσI
        have hle : (1 - ∑ j ∈ W, M j) * (σ - s) ≤ σ - s := by
          have := mul_le_mul_of_nonneg_right hc01.2 (by linarith : (0 : ℝ) ≤ σ - s)
          linarith
        rw [hRt σ, hRt s, hσ, max_eq_left hg0.le, max_eq_left (by linarith)]
        ring
      have hMt : M t = 0 := by
        rw [hMd]; exact rsj_deriv_eq (Rf t) s 0 hev
      refine ⟨Or.inl hMt, by rw [hMt]; exact hev, fun h1 => ?_⟩
      rw [hMt] at h1; norm_num at h1

/-- The deduction scheme: `∑ a_t ≤ ∑ E_t` with `a_t = (R_t + (r - s) M_t - (r - Y_t)⁺)⁺`. -/
theorem rsj_select_sum (m L : ℕ) (hm : 1 ≤ m) (R M Y E Z : ℕ → ℝ) (s r : ℝ) (hsr : s ≤ r)
    (hE : ∀ t, 0 ≤ E t) (hR : ∀ t, 0 ≤ R t) (hM : ∀ t, M t = 0 ∨ M t = 1)
    (hout : ∀ t, L < t + m → R t = 0 ∧ M t = 0)
    (hsep : ∀ t t', t < t' → t' < t + m → M t = 1 → M t' = 0)
    (hid : ∀ t, t + m ≤ L → (0 < R t ∨ M t = 1) →
      ∑ j ∈ Finset.Ico t (t + m), R j = s - Z t)
    (hwin : ∀ i, i + m ≤ L → Y i - Z i ≤ ∑ j ∈ Finset.Ico i (i + m), E j) :
    ∀ n i, L - i = n → ∑ t ∈ Finset.Ico i L, max 0 (R t + (r - s) * M t - max 0 (r - Y t))
      ≤ ∑ t ∈ Finset.Ico i L, E t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i hi
  rcases Nat.lt_or_ge i L with hiL | hiL
  · have ha : ∀ t, max 0 (R t + (r - s) * M t - max 0 (r - Y t)) ≤ R t + (r - s) * M t := by
      intro t
      have h1 : 0 ≤ R t + (r - s) * M t := by
        rcases hM t with h | h <;> rw [h] <;> nlinarith [hR t]
      exact max_le h1 (by linarith [le_max_left 0 (r - Y t)])
    by_cases hpos : 0 < max 0 (R i + (r - s) * M i - max 0 (r - Y i))
    · -- the window that starts at `i` is selected
      have hpos' : 0 < R i + (r - s) * M i - max 0 (r - Y i) := by
        by_contra hc
        push Not at hc
        rw [max_eq_left hc] at hpos
        exact lt_irrefl 0 hpos
      have hRM : 0 < R i ∨ M i = 1 := by
        by_contra hc
        push Not at hc
        have hR0 : R i = 0 := le_antisymm hc.1 (hR i)
        have hM0 : M i = 0 := (hM i).resolve_right hc.2
        rw [hR0, hM0] at hpos'
        linarith [le_max_left 0 (r - Y i)]
      have hiw : i + m ≤ L := by
        by_contra hc
        push Not at hc
        obtain ⟨h1, h2⟩ := hout i hc
        rcases hRM with h | h
        · rw [h1] at h; exact lt_irrefl 0 h
        · rw [h2] at h; norm_num at h
      -- marks in the window sum to at most one
      have hMw : ∑ j ∈ Finset.Ico i (i + m), M j ≤ 1 := by
        rcases rsj_marks_sum (Finset.Ico i (i + m)) M (fun j _ => hM j)
          (fun j hj j' hj' hlt h1 => hsep j j' hlt
            (by rw [Finset.mem_Ico] at hj hj'; omega) h1) with h | h
        · rw [h.1]; norm_num
        · rw [h]
      have hwin_a : ∑ t ∈ Finset.Ico i (i + m), max 0 (R t + (r - s) * M t - max 0 (r - Y t))
          ≤ ∑ t ∈ Finset.Ico i (i + m), E t := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), max_eq_right hpos'.le]
        have h1 : ∑ t ∈ Finset.Ico (i + 1) (i + m),
            max 0 (R t + (r - s) * M t - max 0 (r - Y t))
            ≤ ∑ t ∈ Finset.Ico (i + 1) (i + m), (R t + (r - s) * M t) :=
          Finset.sum_le_sum (fun t _ => ha t)
        have h2 := hid i hiw hRM
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h2 hMw
        rw [Finset.sum_add_distrib, ← Finset.mul_sum] at h1
        have h3 := hwin i hiw
        have h4 := le_max_right 0 (r - Y i)
        have h5 : (r - s) * (M i + ∑ j ∈ Finset.Ico (i + 1) (i + m), M j) ≤ r - s :=
          by nlinarith
        nlinarith
      have hrest := ih (L - (i + m)) (by omega) (i + m) rfl
      rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right i m) hiw,
        ← Finset.sum_Ico_consecutive E (Nat.le_add_right i m) hiw]
      exact add_le_add hwin_a hrest
    · push Not at hpos
      have hrest := ih (L - (i + 1)) (by omega) (i + 1) rfl
      rw [Finset.sum_eq_sum_Ico_succ_bot hiL, Finset.sum_eq_sum_Ico_succ_bot hiL]
      exact add_le_add (hpos.trans (hE i)) hrest
  · rw [Finset.Ico_eq_empty_of_le hiL, Finset.sum_empty, Finset.sum_empty]

/-- Pointwise: each summand of the joint charge is at most `a_t`. -/
theorem rsj_pointwise (R M Y : ℝ) (s r : ℝ) (hsr : s ≤ r) (hR : 0 ≤ R) (hM : M = 0 ∨ M = 1) :
    R * (if r ≤ Y then 1 else 0) + M * min (max 0 (Y - s)) (r - s)
      ≤ max 0 (R + (r - s) * M - max 0 (r - Y)) := by
  by_cases hY : r ≤ Y
  · rw [if_pos hY, max_eq_left (by linarith : r - Y ≤ 0),
      min_eq_right (le_max_of_le_right (by linarith : r - s ≤ Y - s))]
    rcases hM with h | h <;> rw [h]
    · simp only [mul_zero, add_zero, sub_zero, mul_one, zero_mul]
      exact le_max_right _ _
    · simp only [mul_one, one_mul, sub_zero]
      exact le_max_right _ _
  · push Not at hY
    rw [if_neg (not_le.2 hY), max_eq_right (by linarith : 0 ≤ r - Y)]
    rcases hM with h | h <;> rw [h]
    · simp only [mul_zero, zero_mul, add_zero]
      exact le_max_left _ _
    · rw [min_eq_left (max_le (by linarith) (by linarith))]
      simp only [mul_zero, zero_add, one_mul, mul_one]
      apply max_le (le_max_left _ _)
      exact le_max_of_le_right (by linarith)

theorem rsj_select (m L : ℕ) (hm : 1 ≤ m) (R M Y E Z : ℕ → ℝ) (s r : ℝ) (hsr : s ≤ r)
    (hE : ∀ t, 0 ≤ E t) (hR : ∀ t, 0 ≤ R t) (hM : ∀ t, M t = 0 ∨ M t = 1)
    (hout : ∀ t, L < t + m → R t = 0 ∧ M t = 0)
    (hsep : ∀ t t', t < t' → t' < t + m → M t = 1 → M t' = 0)
    (hid : ∀ t, t + m ≤ L → (0 < R t ∨ M t = 1) →
      ∑ j ∈ Finset.Ico t (t + m), R j = s - Z t)
    (hwin : ∀ i, i + m ≤ L → Y i - Z i ≤ ∑ j ∈ Finset.Ico i (i + m), E j) :
    ∑ t ∈ Finset.range L, (R t * (if r ≤ Y t then 1 else 0) +
        M t * min (max 0 (Y t - s)) (r - s))
      ≤ ∑ t ∈ Finset.range L, E t := by
  have h := rsj_select_sum m L hm R M Y E Z s r hsr hE hR hM hout hsep hid hwin (L - 0) 0 rfl
  rw [← Finset.range_eq_Ico] at h
  refine le_trans (Finset.sum_le_sum (fun t _ => ?_)) h
  exact rsj_pointwise (R t) (M t) (Y t) s r hsr (hR t) (hM t)

theorem rsj_R_eq' (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) :
    reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ = rsjR m L d t σ := by
  rw [rsj_R_eq]

theorem solution (m L : ℕ) (hm : 1 ≤ m) (hL : m ≤ L) (d Y E : ℕ → ℝ)
    (s r : ℝ) (hd : ∀ t, 0 ≤ d t) (hE : ∀ t, 0 ≤ E t) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hwin : ∀ i, i + m ≤ L →
      Y i - ∑ j ∈ Finset.Ico i (i + m), d j ≤ ∑ j ∈ Finset.Ico i (i + m), E j) :
    ∑ t ∈ Finset.range L,
        (reversedFirstExpiry m (L - t) (fun i => d (t + i)) s * (if r ≤ Y t then 1 else 0) +
          reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1) *
            min (max 0 (Y t - s)) (r - s))
      ≤ ∑ t ∈ Finset.range L, E t := by
  have hMd : ∀ t, reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1) =
      derivWithin (rsjR m L d t) (Set.Ici s) s := by
    intro t
    unfold reversedFirstMark
    rw [if_pos (lt_add_one s), rsj_R_eq]
  have hout : ∀ t, L < t + m → ∀ σ, rsjR m L d t σ = 0 :=
    fun t ht σ => rsj_R_out m L hm d t ht σ
  have hin : ∀ t, t + m ≤ L → ∀ σ, rsjR m L d t σ =
      max 0 (σ - ∑ j ∈ Finset.range m, d (t + j) -
        ∑ j ∈ Finset.Ico (t + 1) (t + m), rsjR m L d j σ) :=
    fun t ht σ => rsj_R_in m L hm d t ht σ
  have hmk := rsj_marks m L hm (rsjR m L d) (fun t => ∑ j ∈ Finset.range m, d (t + j)) s
    (fun t => reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1)) hMd hout hin
  have hZ : ∀ t, ∑ j ∈ Finset.range m, d (t + j) = ∑ j ∈ Finset.Ico t (t + m), d j := by
    intro t
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine rsj_select m L hm (fun t => reversedFirstExpiry m (L - t) (fun i => d (t + i)) s)
    (fun t => reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1)) Y E
    (fun t => ∑ j ∈ Finset.Ico t (t + m), d j) s r hsr hE ?_ ?_ ?_ ?_ ?_ ?_
  · intro t
    rw [rsj_R_eq']
    rcases Nat.lt_or_ge L (t + m) with ht | ht
    · exact le_of_eq (hout t ht s).symm
    · rw [hin t ht s]; exact le_max_left _ _
  · intro t
    exact (hmk (L - t) t rfl).1
  · intro t ht
    rw [rsj_R_eq', hMd, show rsjR m L d t = fun _ => 0 from funext (hout t ht)]
    simp
  · intro t t' htt' ht'm h1
    exact ((hmk (L - t) t rfl).2.2 h1).2 t' htt' ht'm
  · intro t ht hpos
    simp only [rsj_R_eq'] at hpos ⊢
    have hsplit : ∑ j ∈ Finset.Ico t (t + m), rsjR m L d j s =
        rsjR m L d t s + ∑ j ∈ Finset.Ico (t + 1) (t + m), rsjR m L d j s :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have hR := hin t ht s
    have hg : 0 ≤ s - ∑ j ∈ Finset.range m, d (t + j) -
        ∑ j ∈ Finset.Ico (t + 1) (t + m), rsjR m L d j s := by
      rcases hpos with h | h
      · by_contra hc
        push Not at hc
        rw [hR, max_eq_left hc.le] at h
        exact lt_irrefl 0 h
      · exact ((hmk (L - t) t rfl).2.2 h).1
    rw [max_eq_right hg] at hR
    rw [hsplit, hR, ← hZ t]
    ring
  · exact hwin
