-- Prove2me | solution 1 for PerishableInventory.reversed_store_expectations
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:50:52.242069+00:00
-- url     : https://prove2.me/submissions/8b107b0b-80af-4a98-b4d1-41acf133e660

import Mathlib
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Proof of `reversed_store_expectations` (Lemma 2, Step 3). Pathwise, the expiries `R_t` of
the reversed stores sum to the packing value `P_L(s)` and each is affine with slope
`M_t ∈ {0, 1}` just to the right of `s` (copied from the `reversed_store_joint_charge` proof,
prefix `rse_`). `R_t` and `M_t` are measurable for the demands `D_t, ..., D_{L-1}`, which are
independent of `𝓕_t`, so the expectations factor; stationarity moves `Y_t` to `Y_0`, and
dominated convergence identifies `E ∑ M_t` with `k H'(s)`. -/

/-! ## Recursion and marks (copied from the verified `reversed_store_joint_charge` proof) -/

/-- Packing over the periods `a, ..., a + n - 1` at the constant target `σ`. -/
noncomputable def rseQ (m : ℕ) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) : ℝ :=
  packing m n (fun i => d (a + i)) (fun _ => σ)

/-- Surplus of the window that starts at `a`. -/
noncomputable def rseW (m : ℕ) (d : ℕ → ℝ) (σ : ℝ) (a : ℕ) : ℝ :=
  σ - ∑ j ∈ Finset.range m, d (a + j)

theorem rse_Q_zero (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) (hn : n < m) :
    rseQ m d σ a n = 0 :=
  (packing_recursion m hm _).1 _ n hn

theorem rse_Q_last (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) (hn : m ≤ n) :
    rseQ m d σ a n =
      max (rseQ m d σ a (n - 1)) (rseQ m d σ a (n - m) + rseW m d σ (a + (n - m))) := by
  unfold rseQ
  rw [(packing_recursion m hm _).2.1 _ n hn]
  congr 2
  unfold windowSurplus rseW
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [add_assoc]

theorem rse_max_id (A B C D x y : ℝ) :
    max (max A (B + x)) (max C (D + x) + y) = max (max A (C + y)) (max B (D + y) + x) := by
  have h1 : max C (D + x) + y = max (C + y) (D + y + x) := by
    rw [← max_add_add_right, add_right_comm]
  have h2 : max B (D + y) + x = max (B + x) (D + y + x) := by
    rw [← max_add_add_right]
  rw [h1, h2, max_max_max_comm]

/-- First-window recursion: either the first window is skipped or it is taken. -/
theorem rse_Q_first (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) :
    ∀ n a, m ≤ n → rseQ m d σ a n =
      max (rseQ m d σ (a + 1) (n - 1)) (rseQ m d σ (a + m) (n - m) + rseW m d σ a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn
  have hz := rse_Q_zero m hm d σ
  have hl := rse_Q_last m hm d σ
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
      exact rse_max_id _ _ _ _ _ _

theorem rse_telescope (f : ℕ → ℝ) (a k : ℕ) :
    ∑ j ∈ Finset.Ico a (a + k), (f j - f (j + 1)) = f a - f (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    ring

/-- `R_t(σ) = P_t(σ) - P_{t+1}(σ)` with `P_t` the packing over the periods `t, ..., L - 1`. -/
noncomputable def rseR (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) : ℝ :=
  rseQ m d σ t (L - t) - rseQ m d σ (t + 1) (L - (t + 1))

theorem rse_R_out (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (ht : L < t + m) (σ : ℝ) :
    rseR m L d t σ = 0 := by
  unfold rseR
  rw [rse_Q_zero m hm d σ t (L - t) (by omega), rse_Q_zero m hm d σ (t + 1) _ (by omega),
    sub_zero]

theorem rse_R_in (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (ht : t + m ≤ L) (σ : ℝ) :
    rseR m L d t σ = max 0 (σ - ∑ j ∈ Finset.range m, d (t + j) -
      ∑ j ∈ Finset.Ico (t + 1) (t + m), rseR m L d j σ) := by
  have hT := rse_telescope (fun j => rseQ m d σ j (L - j)) (t + 1) (m - 1)
  have e1 : t + 1 + (m - 1) = t + m := by omega
  rw [e1] at hT
  unfold rseR
  rw [hT, rse_Q_first m hm d σ (L - t) t (by omega)]
  have e2 : L - t - 1 = L - (t + 1) := by omega
  have e3 : L - t - m = L - (t + m) := by omega
  rw [e2, e3, ← max_sub_sub_right, sub_self]
  unfold rseW
  congr 1
  ring

theorem rse_R_eq (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) :
    reversedFirstExpiry m (L - t) (fun i => d (t + i)) = rseR m L d t := by
  funext σ
  unfold reversedFirstExpiry rseR rseQ
  have e : L - t - 1 = L - (t + 1) := by omega
  have e2 : (fun i => d (t + (i + 1))) = (fun i => d (t + 1 + i)) := by
    funext i; congr 1; omega
  rw [e, e2]

/-- Marks in values `{0, 1}` that are pairwise separated inside a finite set sum to `0` (all
zero) or to `1`. -/
theorem rse_marks_sum (W : Finset ℕ) (M : ℕ → ℝ) (hM : ∀ j ∈ W, M j = 0 ∨ M j = 1)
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
theorem rse_deriv_eq (f : ℝ → ℝ) (s c : ℝ)
    (h : ∀ᶠ σ in 𝓝[≥] s, f σ = f s + c * (σ - s)) :
    derivWithin f (Set.Ici s) s = c := by
  have h1 : HasDerivWithinAt (fun σ => f s + c * (σ - s)) c (Set.Ici s) s := by
    have := (((hasDerivAt_id' s).sub_const s).const_mul c).const_add (f s)
    simpa using this.hasDerivWithinAt
  have h2 : HasDerivWithinAt f c (Set.Ici s) s :=
    h1.congr_of_eventuallyEq h (by simp)
  exact h2.derivWithin (uniqueDiffWithinAt_Ici s)

/-- Step 2 (marks), by backward induction on the date. -/
theorem rse_marks (m L : ℕ) (hm : 1 ≤ m) (Rf : ℕ → ℝ → ℝ) (Zs : ℕ → ℝ) (s : ℝ)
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
    have hsum := rse_marks_sum W M (fun j hj => (IH j hj).1)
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
        rw [hMd]; exact rse_deriv_eq (Rf t) s _ hev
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
        rw [hMd]; exact rse_deriv_eq (Rf t) s 0 hev
      refine ⟨Or.inl hMt, by rw [hMt]; exact hev, fun h1 => ?_⟩
      rw [hMt] at h1; norm_num at h1

/-! ## Pathwise facts for a reversed store of any length -/

theorem rse_mark_facts (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    (reversedFirstMark m n d s (s + 1) = 0 ∨ reversedFirstMark m n d s (s + 1) = 1) ∧
    (∀ᶠ σ in 𝓝[≥] s, reversedFirstExpiry m n d σ =
      reversedFirstExpiry m n d s + reversedFirstMark m n d s (s + 1) * (σ - s)) := by
  have hE : reversedFirstExpiry m n d = rseR m n d 0 := by
    have h := rse_R_eq m n d 0
    simp only [Nat.sub_zero, zero_add] at h
    exact h
  have hmk := rse_marks m n hm (rseR m n d) (fun t => ∑ j ∈ Finset.range m, d (t + j)) s
    (fun t => derivWithin (rseR m n d t) (Set.Ici s) s) (fun t => rfl)
    (fun t ht σ => rse_R_out m n hm d t ht σ) (fun t ht σ => rse_R_in m n hm d t ht σ)
    (n - 0) 0 rfl
  have hM : reversedFirstMark m n d s (s + 1) = derivWithin (rseR m n d 0) (Set.Ici s) s := by
    unfold reversedFirstMark
    rw [if_pos (lt_add_one s), hE]
  rw [hM, hE]
  exact ⟨hmk.1, hmk.2.1⟩

theorem rse_R_all_nonneg (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) :
    0 ≤ rseR m L d t σ := by
  rcases Nat.lt_or_ge L (t + m) with ht | ht
  · rw [rse_R_out m L hm d t ht σ]
  · rw [rse_R_in m L hm d t ht σ]; exact le_max_left _ _

theorem rse_R_nonneg (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (σ : ℝ) :
    0 ≤ reversedFirstExpiry m n d σ := by
  have h := rse_R_eq m n d 0
  simp only [Nat.sub_zero, zero_add] at h
  rw [show reversedFirstExpiry m n d = rseR m n d 0 from h]
  exact rse_R_all_nonneg m n hm d 0 σ

theorem rse_R_le (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (σ : ℝ)
    (hσ : 0 ≤ σ) : reversedFirstExpiry m n d σ ≤ σ := by
  have h := rse_R_eq m n d 0
  simp only [Nat.sub_zero, zero_add] at h
  rw [show reversedFirstExpiry m n d = rseR m n d 0 from h]
  rcases Nat.lt_or_ge n (0 + m) with ht | ht
  · rw [rse_R_out m n hm d 0 ht σ]; exact hσ
  · rw [rse_R_in m n hm d 0 ht σ]
    have h1 : 0 ≤ ∑ j ∈ Finset.range m, d (0 + j) := Finset.sum_nonneg (fun j _ => hd _)
    have h2 : 0 ≤ ∑ j ∈ Finset.Ico (0 + 1) (0 + m), rseR m n d j σ :=
      Finset.sum_nonneg (fun j _ => rse_R_all_nonneg m n hm d j σ)
    exact max_le hσ (by linarith)

/-- The reversed-store expiries telescope to the packing value. -/
theorem rse_sum_R (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (σ : ℝ) :
    ∑ t ∈ Finset.range L, reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ =
      packing m L d (fun _ => σ) := by
  have h1 : ∀ t, reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ = rseR m L d t σ := by
    intro t; rw [rse_R_eq]
  rw [Finset.sum_congr rfl (fun t _ => h1 t)]
  have hT : ∑ j ∈ Finset.Ico 0 L, (rseQ m d σ j (L - j) - rseQ m d σ (j + 1) (L - (j + 1))) =
      rseQ m d σ 0 (L - 0) - rseQ m d σ L (L - L) := by
    have := rse_telescope (fun j => rseQ m d σ j (L - j)) 0 L
    rw [zero_add] at this
    exact this
  rw [Finset.range_eq_Ico]
  unfold rseR
  rw [hT, rse_Q_zero m hm d σ L (L - L) (by omega), sub_zero]
  unfold rseQ
  simp only [Nat.sub_zero, zero_add]

/-- Along `s + 1/(j+1)`, the scaled increments of a function that is affine with slope `c` just
to the right of `s` are eventually `c`. -/
theorem rse_seq_lim (f : ℝ → ℝ) (s c : ℝ) (h : ∀ᶠ σ in 𝓝[≥] s, f σ = f s + c * (σ - s)) :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) * (f (s + 1 / ((j : ℝ) + 1)) - f s)) atTop (𝓝 c) := by
  have ht : Tendsto (fun j : ℕ => s + 1 / ((j : ℝ) + 1)) atTop (𝓝[≥] s) := by
    apply tendsto_nhdsWithin_iff.2
    constructor
    · have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add s
      simpa using this
    · exact Eventually.of_forall (fun j => by
        have : (0 : ℝ) ≤ 1 / ((j : ℝ) + 1) := by positivity
        simp only [Set.mem_Ici]; linarith)
  have hev := ht.eventually h
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev] with j hj
  rw [hj]
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- The difference quotient of the packing value tends to the sum of the marks. -/
theorem rse_slope_lim (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    Tendsto (fun σ => (packing m L d (fun _ => σ) - packing m L d (fun _ => s)) / (σ - s))
      (𝓝[>] s)
      (𝓝 (∑ t ∈ Finset.range L, reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1))) := by
  have hall : ∀ᶠ σ in 𝓝[≥] s, ∀ t ∈ Finset.range L,
      reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ =
        reversedFirstExpiry m (L - t) (fun i => d (t + i)) s +
          reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1) * (σ - s) :=
    (Filter.eventually_all_finset _).2
      (fun t _ => (rse_mark_facts m hm (L - t) (fun i => d (t + i)) s).2)
  have hall' := hall.filter_mono (nhdsWithin_mono s Set.Ioi_subset_Ici_self)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hall', self_mem_nhdsWithin] with σ hσ hσs
  have hne : σ - s ≠ 0 := sub_ne_zero.2 (Set.mem_Ioi.1 hσs).ne'
  rw [← rse_sum_R m hm L d σ, ← rse_sum_R m hm L d s, Finset.sum_congr rfl hσ,
    Finset.sum_add_distrib, ← Finset.sum_mul, add_sub_cancel_left, mul_div_assoc,
    div_self hne, mul_one]

/-! ## Measurability -/

theorem rse_packing_meas {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (σ : ℝ) (n : ℕ) (hD : ∀ k < n, Measurable (D k)) :
    Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => σ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => σ)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm _).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => σ)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => σ))
            (packing m (n - m) (fun k => D k ω) (fun _ => σ) +
              (σ - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; rw [(packing_recursion m hm _).2.1 _ n hn]; rfl
      rw [e]
      refine (ih _ (by omega) (fun k hk => hD k (by omega))).max
        ((ih _ (by omega) (fun k hk => hD k (by omega))).add
          (measurable_const.sub (Finset.measurable_sum _ (fun j hj => hD _ ?_))))
      rw [Finset.mem_range] at hj
      omega

theorem rse_R_meas {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (n : ℕ) (hD : ∀ k < n, Measurable (D k)) (σ : ℝ) :
    Measurable (fun ω => reversedFirstExpiry m n (fun k => D k ω) σ) := by
  unfold reversedFirstExpiry
  exact (rse_packing_meas m hm D σ n hD).sub
    (rse_packing_meas m hm (fun k => D (k + 1)) σ (n - 1) (fun k hk => hD (k + 1) (by omega)))

theorem rse_M_meas {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (n : ℕ) (hD : ∀ k < n, Measurable (D k)) (s : ℝ) :
    Measurable (fun ω => reversedFirstMark m n (fun k => D k ω) s (s + 1)) := by
  refine measurable_of_tendsto_metrizable (f := fun (j : ℕ) ω => ((j : ℝ) + 1) *
    (reversedFirstExpiry m n (fun k => D k ω) (s + 1 / ((j : ℝ) + 1)) -
      reversedFirstExpiry m n (fun k => D k ω) s))
    (fun j => measurable_const.mul ((rse_R_meas m hm D n hD _).sub (rse_R_meas m hm D n hD _)))
    ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact rse_seq_lim _ s _ (rse_mark_facts m hm n (fun k => D k ω) s).2

/-! ## Independence of the future demands from the past -/

/-- If `A ⊥ B` and `C ⊥ (A ⊔ B)`, then `(C ⊔ A) ⊥ B`. -/
theorem rse_indep_sup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (A B C : MeasurableSpace Ω) (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (hC : C ≤ mΩ) (hAB : Indep A B P) (hCAB : Indep C (A ⊔ B) P) : Indep (C ⊔ A) B P := by
  set p1 : Set (Set Ω) :=
    {u | ∃ a c, MeasurableSet[A] a ∧ MeasurableSet[C] c ∧ u = a ∩ c} with hp1_def
  have hp1 : IsPiSystem p1 := by
    rintro _ ⟨a1, c1, ha1, hc1, rfl⟩ _ ⟨a2, c2, ha2, hc2, rfl⟩ _
    refine ⟨a1 ∩ a2, c1 ∩ c2, ha1.inter ha2, hc1.inter hc2, ?_⟩
    ext x; simp only [Set.mem_inter_iff]; tauto
  have hgen : C ⊔ A = MeasurableSpace.generateFrom p1 := by
    apply le_antisymm
    · refine sup_le (fun c hc => ?_) (fun a ha => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, c, MeasurableSet.univ, hc, (Set.univ_inter c).symm⟩
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨a, Set.univ, ha, MeasurableSet.univ, (Set.inter_univ a).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨a, c, ha, hc, rfl⟩
      exact MeasurableSet.inter ((le_sup_right : A ≤ C ⊔ A) a ha)
        ((le_sup_left : C ≤ C ⊔ A) c hc)
  refine IndepSets.indep (sup_le hC hA) hB hp1 (@MeasurableSpace.isPiSystem_measurableSet Ω B) hgen
    (@MeasurableSpace.generateFrom_measurableSet Ω B).symm ?_
  rw [IndepSets_iff]
  rintro _ b ⟨a, c, ha, hc, rfl⟩ hb
  have hab : MeasurableSet[A ⊔ B] (a ∩ b) :=
    MeasurableSet.inter ((le_sup_left : A ≤ A ⊔ B) a ha) ((le_sup_right : B ≤ A ⊔ B) b hb)
  have h1 := (Indep_iff _ _ _).1 hCAB c (a ∩ b) hc hab
  have h2 := (Indep_iff _ _ _).1 hCAB c a hc ((le_sup_left : A ≤ A ⊔ B) a ha)
  have h3 := (Indep_iff _ _ _).1 hAB a b ha hb
  calc P (a ∩ c ∩ b) = P (c ∩ (a ∩ b)) := by
        congr 1; ext x; simp only [Set.mem_inter_iff]; tauto
    _ = P c * P (a ∩ b) := h1
    _ = P c * (P a * P b) := by rw [h3]
    _ = P (c ∩ a) * P b := by rw [h2, mul_assoc]
    _ = P (a ∩ c) * P b := by rw [Set.inter_comm]

/-- The σ-algebra of the demands `D_t, ..., D_{t+n-1}`. -/
@[instance_reducible]
noncomputable def rseG {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t n : ℕ) :
    MeasurableSpace π.Ω :=
  ⨆ i ∈ Finset.range n, MeasurableSpace.comap (π.D ((t + i : ℕ) : ℤ)) inferInstance

theorem rseG_meas {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t n i : ℕ) (hi : i < n) :
    Measurable[rseG π t n] (π.D ((t + i : ℕ) : ℤ)) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Finset.range n) =>
    MeasurableSpace.comap (π.D ((t + j : ℕ) : ℤ)) inferInstance) i (Finset.mem_range.2 hi))

theorem rseG_le_F {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t n : ℕ) :
    rseG π t n ≤ π.𝓕 ((t + n : ℕ) : ℤ) := by
  refine iSup₂_le (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  exact (π.meas_D _).comap_le.trans (π.𝓕.mono (by push_cast; omega))

theorem rseG_le {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t n : ℕ) :
    rseG π t n ≤ π.mΩ :=
  (rseG_le_F π t n).trans (π.𝓕.le _)

theorem rseG_indep {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t n : ℕ) :
    Indep (rseG π t n) (π.𝓕 (t : ℤ)) π.P := by
  induction n with
  | zero =>
    have e : rseG π t 0 = ⊥ := by simp [rseG]
    rw [e]; exact indep_bot_left _
  | succ n ih =>
    have e : rseG π t (n + 1) =
        MeasurableSpace.comap (π.D ((t + n : ℕ) : ℤ)) inferInstance ⊔ rseG π t n := by
      simp only [rseG, Finset.range_add_one, Finset.iSup_insert]
    rw [e]
    have hDm : Measurable (π.D ((t + n : ℕ) : ℤ)) := (π.meas_D _).mono (π.𝓕.le _) le_rfl
    have hB : π.𝓕 (t : ℤ) ≤ π.𝓕 ((t + n : ℕ) : ℤ) := π.𝓕.mono (by push_cast; omega)
    refine rse_indep_sup _ _ _ (rseG_le π t n) (π.𝓕.le _) hDm.comap_le ih ?_
    exact indep_of_indep_of_le_right (π.indep _) (sup_le (rseG_le_F π t n) hB)

/-- Expectations of products factor across independent σ-algebras. -/
theorem rse_integral_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (G F : MeasurableSpace Ω) (hGF : Indep G F P) (hG : G ≤ mΩ)
    (hF : F ≤ mΩ) (f g : Ω → ℝ) (hf : Measurable[G] f) (hg : Measurable[F] g) :
    ∫ ω, f ω * g ω ∂P = (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P := by
  have hind : IndepFun f g P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hGF hg.comap_le) hf.comap_le
  exact hind.integral_fun_mul_eq_mul_integral (hf.mono hG le_rfl).aestronglyMeasurable
    (hg.mono hF le_rfl).aestronglyMeasurable

/-! ## Stationarity -/

theorem rse_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

theorem rse_stockFun_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => ∑ k ∈ Finset.range m, postOrder m z.1 z.2 k) :=
  Finset.measurable_sum _ (fun k _ => rse_postOrder_meas m k)

theorem rse_stock_meas {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) :
    Measurable[π.𝓕 t] (π.stock t) :=
  (rse_stockFun_meas m).comp ((π.meas_x t).prodMk (π.meas_y t))

theorem rse_stat {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (φ : ℝ → ℝ)
    (hφ : Measurable φ) (t : ℤ) :
    ∫ ω, φ (π.stock t ω) ∂π.P = ∫ ω, φ (π.stock 0 ω) ∂π.P := by
  have hx : ∀ s, Measurable (π.x s) := fun s => (π.meas_x s).mono (π.𝓕.le s) le_rfl
  have hy : ∀ s, Measurable (π.y s) := fun s => (π.meas_y s).mono (π.𝓕.le s) le_rfl
  have hD : ∀ s, Measurable (π.D s) := fun s => (π.meas_D s).mono (π.𝓕.le (s + 1)) le_rfl
  have hΦ : Measurable (fun ω (t' : ℤ) => (π.x (t' + t) ω, π.y (t' + t) ω, π.D (t' + t) ω)) :=
    measurable_pi_lambda _ (fun t' => (hx _).prodMk ((hy _).prodMk (hD _)))
  have hΦ0 : Measurable (fun ω (t' : ℤ) => (π.x t' ω, π.y t' ω, π.D t' ω)) :=
    measurable_pi_lambda _ (fun t' => (hx _).prodMk ((hy _).prodMk (hD _)))
  have hΨ : Measurable (fun z : ℤ → (ℕ → ℝ) × ℝ × ℝ =>
      φ (∑ k ∈ Finset.range m, postOrder m (z 0).1 (z 0).2.1 k)) :=
    hφ.comp ((rse_stockFun_meas m).comp
      (((measurable_pi_apply 0).fst).prodMk (measurable_pi_apply 0).snd.fst))
  have h1 : ∫ ω, φ (π.stock t ω) ∂π.P =
      ∫ z, φ (∑ k ∈ Finset.range m, postOrder m (z 0).1 (z 0).2.1 k)
        ∂(π.P.map (fun ω (t' : ℤ) => (π.x (t' + t) ω, π.y (t' + t) ω, π.D (t' + t) ω))) := by
    rw [integral_map hΦ.aemeasurable hΨ.aestronglyMeasurable]
    simp only [zero_add]
    rfl
  rw [h1, π.stationary t, integral_map hΦ0.aemeasurable hΨ.aestronglyMeasurable]
  rfl

theorem rse_ind_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (Y : Ω → ℝ)
    (hY : Measurable Y) (r : ℝ) :
    ∫ ω, (if r ≤ Y ω then (1 : ℝ) else 0) ∂P = (P {ω | r ≤ Y ω}).toReal := by
  have hS : MeasurableSet {ω | r ≤ Y ω} := measurableSet_le measurable_const hY
  have e : (fun ω => if r ≤ Y ω then (1 : ℝ) else 0) = Set.indicator {ω | r ≤ Y ω} 1 := by
    funext ω; simp [Set.indicator_apply]
  rw [e, integral_indicator_one hS, measureReal_def]

/-! ## The derivative of `H` by dominated convergence -/

theorem rse_deriv {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℝ → Ω → ℝ) (G : Ω → ℝ) (K k : ℝ) (hk : k ≠ 0) (H : ℝ → ℝ) (s : ℝ)
    (hH : ∀ u, H u = (∫ ω, F u ω ∂P) / k)
    (hmeas : ∀ u, Measurable (F u)) (hint : ∀ u, Integrable (F u) P)
    (hlip : ∀ u ω, |F u ω - F s ω| ≤ K * |u - s|)
    (hlim : ∀ ω, Tendsto (fun u => (F u ω - F s ω) / (u - s)) (𝓝[>] s) (𝓝 (G ω))) :
    derivWithin H (Set.Ici s) s = (∫ ω, G ω ∂P) / k := by
  have hDCT : Tendsto (fun u => ∫ ω, (F u ω - F s ω) / (u - s) ∂P) (𝓝[>] s)
      (𝓝 (∫ ω, G ω ∂P)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => K) ?_ ?_
      (integrable_const K) (ae_of_all _ hlim)
    · exact Eventually.of_forall
        (fun u => (((hmeas u).sub (hmeas s)).div_const _).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      refine ae_of_all _ (fun ω => ?_)
      have hu' : 0 < u - s := sub_pos.2 (Set.mem_Ioi.1 hu)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hu', div_le_iff₀ hu']
      have := hlip u ω
      rwa [abs_of_pos hu'] at this
  have hslope : Tendsto (slope H s) (𝓝[>] s) (𝓝 ((∫ ω, G ω ∂P) / k)) := by
    refine (hDCT.div_const k).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u - s ≠ 0 := sub_ne_zero.2 (Set.mem_Ioi.1 hu).ne'
    rw [slope_def_field, hH u, hH s, integral_div, integral_sub (hint u) (hint s)]
    field_simp
  have hder : HasDerivWithinAt H ((∫ ω, G ω ∂P) / k) (Set.Ioi s) s :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).2 hslope
  exact hder.Ici_of_Ioi.derivWithin (uniqueDiffWithinAt_Ici s)

/-! ## Bounds (copied from verified sketches) -/

/-- Pathwise, `|P_n(s) - P_n(t)| ≤ n |s - t|` (from `one_level_guarantee_root`). -/
theorem rse_packing_lip (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s t : ℝ) (n : ℕ) :
    |packing m n d (fun _ => s) - packing m n d (fun _ => t)| ≤ n * |s - t| := by
  obtain ⟨h0, h1, -⟩ := packing_recursion m hm d
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · rw [h0 _ n hn, h0 _ n hn, sub_self, abs_zero]; positivity
    · rw [h1 _ n hn, h1 _ n hn]
      have ha := ih (n - 1) (by omega)
      have hb := ih (n - m) (by omega)
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hc1 : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
      have hc2 : ((n - m : ℕ) : ℝ) + 1 ≤ n := by rw [Nat.cast_sub hn]; linarith
      have habs := abs_nonneg (s - t)
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
      · nlinarith
      · simp only [windowSurplus]
        rw [abs_le] at hb ⊢
        have h3 := neg_abs_le (s - t)
        have h4 := le_abs_self (s - t)
        have h5 : ((n - m : ℕ) : ℝ) * |s - t| + |s - t| ≤ n * |s - t| := by nlinarith
        constructor <;> linarith [hb.1, hb.2]

/-- Packing values are nonnegative (from `expiry_cost_shelf_life_bound`). -/
theorem rse_packing_nonneg (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
    0 ≤ packing m n d y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 y n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 y n hn]
      exact le_max_of_le_left (ih (n - 1) (by omega))

/-- With nonnegative demands, the packing value at the zero target is at most 0
(from `fixed_block_guarantee_root`). -/
theorem rse_packing_zero_nonpos (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t)
    (n : ℕ) : packing m n d (fun _ => 0) ≤ 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have pr := packing_recursion m hm d
    by_cases hn : n < m
    · rw [pr.1 _ n hn]
    · rw [not_lt] at hn
      rw [pr.2.1 _ n hn]
      refine max_le (ih (n - 1) (by omega)) ?_
      have hW : windowSurplus m d (fun _ => 0) (n - m) ≤ 0 := by
        unfold windowSurplus
        have : 0 ≤ ∑ j ∈ Finset.range m, d (n - m + j) := Finset.sum_nonneg (fun j _ => hd _)
        linarith
      have hP := ih (n - m) (by omega)
      linarith

/-- Demands are nonnegative almost surely (from `expiry_at_and_above_fixed_level`). -/
theorem rse_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) {m : ℕ}
    (π : StationaryPolicy μ m) : ∀ᵐ ω ∂π.P, ∀ t : ℤ, 0 ≤ π.D t ω := by
  rw [ae_all_iff]
  intro t
  have hDm : Measurable (π.D t) := (π.meas_D t).mono (π.𝓕.le (t + 1)) le_rfl
  have h1 : π.P (π.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := π.P) hDm (measurableSet_Iio (a := (0 : ℝ)))
    rw [π.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ π.D t ω} = π.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

theorem rse_bd1 (R s Y r : ℝ) (h0 : 0 ≤ R) (h1 : R ≤ s) :
    ‖R * (if r ≤ Y then (1 : ℝ) else 0)‖ ≤ s := by
  split_ifs with hY
  · rw [mul_one, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  · rw [mul_zero, norm_zero]; exact h0.trans h1

theorem rse_bd2 (M Y s r : ℝ) (hM : M = 0 ∨ M = 1) (hsr : s ≤ r) :
    ‖M * min (max 0 (Y - s)) (r - s)‖ ≤ r - s := by
  have hg0 : 0 ≤ min (max 0 (Y - s)) (r - s) := le_min (le_max_left _ _) (by linarith)
  have hg1 : min (max 0 (Y - s)) (r - s) ≤ r - s := min_le_right _ _
  rcases hM with h | h <;> rw [h]
  · rw [zero_mul, norm_zero]; linarith
  · rw [one_mul, Real.norm_eq_abs, abs_of_nonneg hg0]; exact hg1

/-! ## Main result -/

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p : ℝ)
    (hh : 0 < h) (hp : 0 < p) (π : StationaryPolicy μ m)
    (hY : ∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p)
    (L : ℕ) (hL : m ≤ L) (H : ℝ → ℝ)
    (hH : ∀ u : ℝ, H u =
      (∫ ω, packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => u) ∂π.P) / ((L - m + 1 : ℕ) : ℝ))
    (s r : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) (hr : r ≤ nvTarget μ h p) :
    Integrable (fun ω => ∑ t ∈ Finset.range L,
        (reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s *
            (if r ≤ π.stock (t : ℤ) ω then 1 else 0) +
          reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1) *
            min (max 0 (π.stock (t : ℤ) ω - s)) (r - s))) π.P ∧
      ∫ ω, ∑ t ∈ Finset.range L,
          (reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s *
              (if r ≤ π.stock (t : ℤ) ω then 1 else 0) +
            reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1) *
              min (max 0 (π.stock (t : ℤ) ω - s)) (r - s)) ∂π.P
        = ((L - m + 1 : ℕ) : ℝ) * (H s * (π.P {ω | r ≤ π.stock 0 ω}).toReal +
            derivWithin H (Set.Ici s) s * ∫ ω, min (max 0 (π.stock 0 ω - s)) (r - s) ∂π.P) := by
  have hDm : ∀ t, Measurable (π.D t) := fun t => (π.meas_D t).mono (π.𝓕.le (t + 1)) le_rfl
  have hk : ((L - m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have hnn := rse_demand_nonneg hμ π
  -- `R_t` and `M_t` are measurable for the demands `D_t, ..., D_{L-1}`
  have hRG : ∀ t : ℕ, Measurable[rseG π t (L - t)]
      (fun ω => reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s) :=
    fun t => rse_R_meas m hm (fun i ω => π.D ((t + i : ℕ) : ℤ) ω) (L - t)
      (fun k hk => rseG_meas π t (L - t) k hk) s
  have hMG : ∀ t : ℕ, Measurable[rseG π t (L - t)]
      (fun ω => reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1)) :=
    fun t => rse_M_meas m hm (fun i ω => π.D ((t + i : ℕ) : ℤ) ω) (L - t)
      (fun k hk => rseG_meas π t (L - t) k hk) s
  have hRm : ∀ t : ℕ, Measurable
      (fun ω => reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s) :=
    fun t => (hRG t).mono (rseG_le π t (L - t)) le_rfl
  have hMm : ∀ t : ℕ, Measurable
      (fun ω => reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1)) :=
    fun t => (hMG t).mono (rseG_le π t (L - t)) le_rfl
  -- functions of `Y_t` are measurable for `𝓕_t`
  have hφ : Measurable (fun y : ℝ => if r ≤ y then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hψ : Measurable (fun y : ℝ => min (max 0 (y - s)) (r - s)) :=
    (measurable_const.max (measurable_id.sub_const s)).min measurable_const
  have hIF : ∀ t : ℕ, Measurable[π.𝓕 (t : ℤ)]
      (fun ω => if r ≤ π.stock (t : ℤ) ω then (1 : ℝ) else 0) :=
    fun t => hφ.comp (rse_stock_meas π t)
  have hJF : ∀ t : ℕ, Measurable[π.𝓕 (t : ℤ)]
      (fun ω => min (max 0 (π.stock (t : ℤ) ω - s)) (r - s)) :=
    fun t => hψ.comp (rse_stock_meas π t)
  have hIm : ∀ t : ℕ, Measurable (fun ω => if r ≤ π.stock (t : ℤ) ω then (1 : ℝ) else 0) :=
    fun t => (hIF t).mono (π.𝓕.le _) le_rfl
  have hJm : ∀ t : ℕ, Measurable (fun ω => min (max 0 (π.stock (t : ℤ) ω - s)) (r - s)) :=
    fun t => (hJF t).mono (π.𝓕.le _) le_rfl
  -- pathwise facts
  have hM01 : ∀ (t : ℕ) ω,
      reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1) = 0 ∨
        reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1) = 1 :=
    fun t ω => (rse_mark_facts m hm (L - t) _ s).1
  have hR0 : ∀ (t : ℕ) ω,
      0 ≤ reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s :=
    fun t ω => rse_R_nonneg m hm _ _ s
  have hRs : ∀ t : ℕ, ∀ᵐ ω ∂π.P,
      reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s ≤ s :=
    fun t => hnn.mono (fun ω hω => rse_R_le m hm _ _ (fun k => hω _) s hs)
  -- integrability
  have hRi : ∀ t : ℕ, Integrable
      (fun ω => reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s) π.P := by
    intro t
    refine Integrable.of_bound (hRm t).aestronglyMeasurable s ((hRs t).mono (fun ω hω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hR0 t ω)]; exact hω
  have hMi : ∀ t : ℕ, Integrable
      (fun ω => reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1))
      π.P := by
    intro t
    refine Integrable.of_bound (hMm t).aestronglyMeasurable 1 (ae_of_all _ (fun ω => ?_))
    rcases hM01 t ω with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have hRI : ∀ t : ℕ, Integrable
      (fun ω => reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s *
        (if r ≤ π.stock (t : ℤ) ω then 1 else 0)) π.P := by
    intro t
    refine Integrable.of_bound ((hRm t).mul (hIm t)).aestronglyMeasurable s
      ((hRs t).mono (fun ω hω => rse_bd1 _ _ _ _ (hR0 t ω) hω))
  have hMJ : ∀ t : ℕ, Integrable
      (fun ω => reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1) *
        min (max 0 (π.stock (t : ℤ) ω - s)) (r - s)) π.P := by
    intro t
    exact Integrable.of_bound ((hMm t).mul (hJm t)).aestronglyMeasurable (r - s)
      (ae_of_all _ (fun ω => rse_bd2 _ _ _ _ (hM01 t ω) hsr))
  have hterm_int : ∀ t ∈ Finset.range L, Integrable
      (fun ω => reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s *
          (if r ≤ π.stock (t : ℤ) ω then 1 else 0) +
        reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1) *
          min (max 0 (π.stock (t : ℤ) ω - s)) (r - s)) π.P :=
    fun t _ => (hRI t).add (hMJ t)
  refine ⟨integrable_finsetSum _ hterm_int, ?_⟩
  rw [integral_finsetSum _ hterm_int]
  -- independence and stationarity, term by term
  have hterm : ∀ t ∈ Finset.range L,
      ∫ ω, (reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s *
          (if r ≤ π.stock (t : ℤ) ω then 1 else 0) +
        reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1) *
          min (max 0 (π.stock (t : ℤ) ω - s)) (r - s)) ∂π.P =
      (∫ ω, reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s ∂π.P) *
          (π.P {ω | r ≤ π.stock 0 ω}).toReal +
        (∫ ω, reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1)
          ∂π.P) * ∫ ω, min (max 0 (π.stock 0 ω - s)) (r - s) ∂π.P := by
    intro t _
    rw [integral_add (hRI t) (hMJ t),
      rse_integral_mul _ _ (rseG_indep π t (L - t)) (rseG_le π t (L - t)) (π.𝓕.le _) _ _
        (hRG t) (hIF t),
      rse_integral_mul _ _ (rseG_indep π t (L - t)) (rseG_le π t (L - t)) (π.𝓕.le _) _ _
        (hMG t) (hJF t),
      rse_stat π _ hφ (t : ℤ), rse_stat π _ hψ (t : ℤ),
      rse_ind_integral π.P _ ((rse_stock_meas π 0).mono (π.𝓕.le _) le_rfl) r]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← integral_finsetSum _ (fun t _ => hRi t), ← integral_finsetSum _ (fun t _ => hMi t)]
  -- the sum of the expiries is the packing value
  have hsumR : ∫ ω, ∑ t ∈ Finset.range L,
      reversedFirstExpiry m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s ∂π.P =
      ∫ ω, packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => s) ∂π.P := by
    congr 1; funext ω; exact rse_sum_R m hm L (fun k : ℕ => π.D (k : ℤ) ω) s
  -- the derivative of `H` by dominated convergence
  have hPint : ∀ u : ℝ,
      Integrable (fun ω => packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => u)) π.P := by
    intro u
    refine Integrable.of_bound (rse_packing_meas m hm (fun k ω => π.D (k : ℤ) ω) u L
      (fun k _ => hDm _)).aestronglyMeasurable (L * |u|) (hnn.mono (fun ω hω => ?_))
    have h0 : packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => 0) = 0 :=
      le_antisymm (rse_packing_zero_nonpos m hm _ (fun k => hω _) L)
        (rse_packing_nonneg m hm _ _ L)
    have h1 := rse_packing_lip m hm (fun k : ℕ => π.D (k : ℤ) ω) u 0 L
    rw [h0, sub_zero, sub_zero] at h1
    rw [Real.norm_eq_abs]; exact h1
  have hderiv : derivWithin H (Set.Ici s) s =
      (∫ ω, ∑ t ∈ Finset.range L,
        reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1) ∂π.P) /
        ((L - m + 1 : ℕ) : ℝ) :=
    rse_deriv π.P (fun u ω => packing m L (fun k : ℕ => π.D (k : ℤ) ω) (fun _ => u))
      (fun ω => ∑ t ∈ Finset.range L,
        reversedFirstMark m (L - t) (fun i : ℕ => π.D ((t + i : ℕ) : ℤ) ω) s (s + 1))
      L _ hk H s hH
      (fun u => rse_packing_meas m hm (fun k ω => π.D (k : ℤ) ω) u L (fun k _ => hDm _))
      hPint (fun u ω => rse_packing_lip m hm _ u s L)
      (fun ω => rse_slope_lim m hm L (fun k : ℕ => π.D (k : ℤ) ω) s)
  rw [hsumR, hderiv, hH s]
  field_simp
