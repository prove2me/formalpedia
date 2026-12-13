-- Prove2me | solution 1 for PerishableInventory.time_average_expiry_charge
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-13T18:51:26.316771+00:00
-- url     : https://prove2.me/submissions/4e852acb-4340-427b-a5d3-12d4f54c010e

import Mathlib
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Proof of `time_average_expiry_charge`, a time-averaged variant of Lemma 2 (eq. (5)) of
"A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems" for any admissible
policy on any demand environment; no stationarity is used. It imports only the PROVED item
`packing_recursion`. For each block start `j < n`, the pathwise charge bound (B.3) (the proof of
`reversed_store_joint_charge`, copied below) holds on the dates `j, ..., j + L - 1`, by the FIFO
window inequality. The reversed expiry `R_t` and mark `M_t` of block `j` are functions of
`D_{j+t}, ..., D_{j+L-1}`, which are independent of `𝓕_{j+t}` (hence of `Y_{j+t}`) and have the
law `μ^{L-t}` for every `j`; so the expectations factor, with `∑_t E R_t = k H(s)` and
`∑_t E M_t = k H'(s)` (dominated convergence, copied from `reversed_store_expectations`).
Summing over `j < n`, every date is covered by at most `L` pairs `(j, t)`, and the dates `u < n`
missed for an offset `t` cost at most `L` terms; convexity of `H` turns the error
`L (H(s) + H'(s) (r - s))` into `L H(r)`. -/

/-! ## Recursion and marks (copied from the verified `reversed_store_joint_charge` proof) -/

/-- Packing over the periods `a, ..., a + n - 1` at the constant target `σ`. -/
noncomputable def taQ (m : ℕ) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) : ℝ :=
  packing m n (fun i => d (a + i)) (fun _ => σ)

/-- Surplus of the window that starts at `a`. -/
noncomputable def taW (m : ℕ) (d : ℕ → ℝ) (σ : ℝ) (a : ℕ) : ℝ :=
  σ - ∑ j ∈ Finset.range m, d (a + j)

theorem ta_Q_zero (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) (hn : n < m) :
    taQ m d σ a n = 0 :=
  (packing_recursion m hm _).1 _ n hn

theorem ta_Q_last (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) (hn : m ≤ n) :
    taQ m d σ a n =
      max (taQ m d σ a (n - 1)) (taQ m d σ a (n - m) + taW m d σ (a + (n - m))) := by
  unfold taQ
  rw [(packing_recursion m hm _).2.1 _ n hn]
  congr 2
  unfold windowSurplus taW
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [add_assoc]

theorem ta_max_id (A B C D x y : ℝ) :
    max (max A (B + x)) (max C (D + x) + y) = max (max A (C + y)) (max B (D + y) + x) := by
  have h1 : max C (D + x) + y = max (C + y) (D + y + x) := by
    rw [← max_add_add_right, add_right_comm]
  have h2 : max B (D + y) + x = max (B + x) (D + y + x) := by
    rw [← max_add_add_right]
  rw [h1, h2, max_max_max_comm]

/-- First-window recursion: either the first window is skipped or it is taken. -/
theorem ta_Q_first (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) :
    ∀ n a, m ≤ n → taQ m d σ a n =
      max (taQ m d σ (a + 1) (n - 1)) (taQ m d σ (a + m) (n - m) + taW m d σ a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn
  have hz := ta_Q_zero m hm d σ
  have hl := ta_Q_last m hm d σ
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
      exact ta_max_id _ _ _ _ _ _

theorem ta_telescope (f : ℕ → ℝ) (a k : ℕ) :
    ∑ j ∈ Finset.Ico a (a + k), (f j - f (j + 1)) = f a - f (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    ring

/-- `R_t(σ) = P_t(σ) - P_{t+1}(σ)` with `P_t` the packing over the periods `t, ..., L - 1`. -/
noncomputable def taR (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) : ℝ :=
  taQ m d σ t (L - t) - taQ m d σ (t + 1) (L - (t + 1))

theorem ta_R_out (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (ht : L < t + m) (σ : ℝ) :
    taR m L d t σ = 0 := by
  unfold taR
  rw [ta_Q_zero m hm d σ t (L - t) (by omega), ta_Q_zero m hm d σ (t + 1) _ (by omega),
    sub_zero]

theorem ta_R_in (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (ht : t + m ≤ L) (σ : ℝ) :
    taR m L d t σ = max 0 (σ - ∑ j ∈ Finset.range m, d (t + j) -
      ∑ j ∈ Finset.Ico (t + 1) (t + m), taR m L d j σ) := by
  have hT := ta_telescope (fun j => taQ m d σ j (L - j)) (t + 1) (m - 1)
  have e1 : t + 1 + (m - 1) = t + m := by omega
  rw [e1] at hT
  unfold taR
  rw [hT, ta_Q_first m hm d σ (L - t) t (by omega)]
  have e2 : L - t - 1 = L - (t + 1) := by omega
  have e3 : L - t - m = L - (t + m) := by omega
  rw [e2, e3, ← max_sub_sub_right, sub_self]
  unfold taW
  congr 1
  ring

theorem ta_R_eq (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) :
    reversedFirstExpiry m (L - t) (fun i => d (t + i)) = taR m L d t := by
  funext σ
  unfold reversedFirstExpiry taR taQ
  have e : L - t - 1 = L - (t + 1) := by omega
  have e2 : (fun i => d (t + (i + 1))) = (fun i => d (t + 1 + i)) := by
    funext i; congr 1; omega
  rw [e, e2]

/-- Marks in values `{0, 1}` that are pairwise separated inside a finite set sum to `0` (all
zero) or to `1`. -/
theorem ta_marks_sum (W : Finset ℕ) (M : ℕ → ℝ) (hM : ∀ j ∈ W, M j = 0 ∨ M j = 1)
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
theorem ta_deriv_eq (f : ℝ → ℝ) (s c : ℝ)
    (h : ∀ᶠ σ in 𝓝[≥] s, f σ = f s + c * (σ - s)) :
    derivWithin f (Set.Ici s) s = c := by
  have h1 : HasDerivWithinAt (fun σ => f s + c * (σ - s)) c (Set.Ici s) s := by
    have := (((hasDerivAt_id' s).sub_const s).const_mul c).const_add (f s)
    simpa using this.hasDerivWithinAt
  have h2 : HasDerivWithinAt f c (Set.Ici s) s :=
    h1.congr_of_eventuallyEq h (by simp)
  exact h2.derivWithin (uniqueDiffWithinAt_Ici s)

/-- Step 2 (marks), by backward induction on the date. -/
theorem ta_marks (m L : ℕ) (hm : 1 ≤ m) (Rf : ℕ → ℝ → ℝ) (Zs : ℕ → ℝ) (s : ℝ)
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
    have hsum := ta_marks_sum W M (fun j hj => (IH j hj).1)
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
        rw [hMd]; exact ta_deriv_eq (Rf t) s _ hev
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
        rw [hMd]; exact ta_deriv_eq (Rf t) s 0 hev
      refine ⟨Or.inl hMt, by rw [hMt]; exact hev, fun h1 => ?_⟩
      rw [hMt] at h1; norm_num at h1

/-! ## Pathwise facts for a reversed store of any length -/

theorem ta_mark_facts (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    (reversedFirstMark m n d s (s + 1) = 0 ∨ reversedFirstMark m n d s (s + 1) = 1) ∧
    (∀ᶠ σ in 𝓝[≥] s, reversedFirstExpiry m n d σ =
      reversedFirstExpiry m n d s + reversedFirstMark m n d s (s + 1) * (σ - s)) := by
  have hE : reversedFirstExpiry m n d = taR m n d 0 := by
    have h := ta_R_eq m n d 0
    simp only [Nat.sub_zero, zero_add] at h
    exact h
  have hmk := ta_marks m n hm (taR m n d) (fun t => ∑ j ∈ Finset.range m, d (t + j)) s
    (fun t => derivWithin (taR m n d t) (Set.Ici s) s) (fun t => rfl)
    (fun t ht σ => ta_R_out m n hm d t ht σ) (fun t ht σ => ta_R_in m n hm d t ht σ)
    (n - 0) 0 rfl
  have hM : reversedFirstMark m n d s (s + 1) = derivWithin (taR m n d 0) (Set.Ici s) s := by
    unfold reversedFirstMark
    rw [if_pos (lt_add_one s), hE]
  rw [hM, hE]
  exact ⟨hmk.1, hmk.2.1⟩

theorem ta_R_all_nonneg (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) :
    0 ≤ taR m L d t σ := by
  rcases Nat.lt_or_ge L (t + m) with ht | ht
  · rw [ta_R_out m L hm d t ht σ]
  · rw [ta_R_in m L hm d t ht σ]; exact le_max_left _ _

theorem ta_R_nonneg (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (σ : ℝ) :
    0 ≤ reversedFirstExpiry m n d σ := by
  have h := ta_R_eq m n d 0
  simp only [Nat.sub_zero, zero_add] at h
  rw [show reversedFirstExpiry m n d = taR m n d 0 from h]
  exact ta_R_all_nonneg m n hm d 0 σ

theorem ta_R_le (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (σ : ℝ)
    (hσ : 0 ≤ σ) : reversedFirstExpiry m n d σ ≤ σ := by
  have h := ta_R_eq m n d 0
  simp only [Nat.sub_zero, zero_add] at h
  rw [show reversedFirstExpiry m n d = taR m n d 0 from h]
  rcases Nat.lt_or_ge n (0 + m) with ht | ht
  · rw [ta_R_out m n hm d 0 ht σ]; exact hσ
  · rw [ta_R_in m n hm d 0 ht σ]
    have h1 : 0 ≤ ∑ j ∈ Finset.range m, d (0 + j) := Finset.sum_nonneg (fun j _ => hd _)
    have h2 : 0 ≤ ∑ j ∈ Finset.Ico (0 + 1) (0 + m), taR m n d j σ :=
      Finset.sum_nonneg (fun j _ => ta_R_all_nonneg m n hm d j σ)
    exact max_le hσ (by linarith)

/-- The reversed-store expiries telescope to the packing value. -/
theorem ta_sum_R (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (σ : ℝ) :
    ∑ t ∈ Finset.range L, reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ =
      packing m L d (fun _ => σ) := by
  have h1 : ∀ t, reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ = taR m L d t σ := by
    intro t; rw [ta_R_eq]
  rw [Finset.sum_congr rfl (fun t _ => h1 t)]
  have hT : ∑ j ∈ Finset.Ico 0 L, (taQ m d σ j (L - j) - taQ m d σ (j + 1) (L - (j + 1))) =
      taQ m d σ 0 (L - 0) - taQ m d σ L (L - L) := by
    have := ta_telescope (fun j => taQ m d σ j (L - j)) 0 L
    rw [zero_add] at this
    exact this
  rw [Finset.range_eq_Ico]
  unfold taR
  rw [hT, ta_Q_zero m hm d σ L (L - L) (by omega), sub_zero]
  unfold taQ
  simp only [Nat.sub_zero, zero_add]

/-- Along `s + 1/(j+1)`, the scaled increments of a function that is affine with slope `c` just
to the right of `s` are eventually `c`. -/
theorem ta_seq_lim (f : ℝ → ℝ) (s c : ℝ) (h : ∀ᶠ σ in 𝓝[≥] s, f σ = f s + c * (σ - s)) :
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
theorem ta_slope_lim (m : ℕ) (hm : 1 ≤ m) (L : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    Tendsto (fun σ => (packing m L d (fun _ => σ) - packing m L d (fun _ => s)) / (σ - s))
      (𝓝[>] s)
      (𝓝 (∑ t ∈ Finset.range L, reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1))) := by
  have hall : ∀ᶠ σ in 𝓝[≥] s, ∀ t ∈ Finset.range L,
      reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ =
        reversedFirstExpiry m (L - t) (fun i => d (t + i)) s +
          reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1) * (σ - s) :=
    (Filter.eventually_all_finset _).2
      (fun t _ => (ta_mark_facts m hm (L - t) (fun i => d (t + i)) s).2)
  have hall' := hall.filter_mono (nhdsWithin_mono s Set.Ioi_subset_Ici_self)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hall', self_mem_nhdsWithin] with σ hσ hσs
  have hne : σ - s ≠ 0 := sub_ne_zero.2 (Set.mem_Ioi.1 hσs).ne'
  rw [← ta_sum_R m hm L d σ, ← ta_sum_R m hm L d s, Finset.sum_congr rfl hσ,
    Finset.sum_add_distrib, ← Finset.sum_mul, add_sub_cancel_left, mul_div_assoc,
    div_self hne, mul_one]

/-! ## Measurability -/

theorem ta_packing_meas {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : ℕ) (hm : 1 ≤ m)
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

theorem ta_R_meas {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (n : ℕ) (hD : ∀ k < n, Measurable (D k)) (σ : ℝ) :
    Measurable (fun ω => reversedFirstExpiry m n (fun k => D k ω) σ) := by
  unfold reversedFirstExpiry
  exact (ta_packing_meas m hm D σ n hD).sub
    (ta_packing_meas m hm (fun k => D (k + 1)) σ (n - 1) (fun k hk => hD (k + 1) (by omega)))

theorem ta_M_meas {Ω : Type*} {mΩ : MeasurableSpace Ω} (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (n : ℕ) (hD : ∀ k < n, Measurable (D k)) (s : ℝ) :
    Measurable (fun ω => reversedFirstMark m n (fun k => D k ω) s (s + 1)) := by
  refine measurable_of_tendsto_metrizable (f := fun (j : ℕ) ω => ((j : ℝ) + 1) *
    (reversedFirstExpiry m n (fun k => D k ω) (s + 1 / ((j : ℝ) + 1)) -
      reversedFirstExpiry m n (fun k => D k ω) s))
    (fun j => measurable_const.mul ((ta_R_meas m hm D n hD _).sub (ta_R_meas m hm D n hD _)))
    ?_
  rw [tendsto_pi_nhds]
  intro ω
  exact ta_seq_lim _ s _ (ta_mark_facts m hm n (fun k => D k ω) s).2

theorem ta_integral_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (G F : MeasurableSpace Ω) (hGF : Indep G F P) (hG : G ≤ mΩ)
    (hF : F ≤ mΩ) (f g : Ω → ℝ) (hf : Measurable[G] f) (hg : Measurable[F] g) :
    ∫ ω, f ω * g ω ∂P = (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P := by
  have hind : IndepFun f g P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hGF hg.comap_le) hf.comap_le
  exact hind.integral_fun_mul_eq_mul_integral (hf.mono hG le_rfl).aestronglyMeasurable
    (hg.mono hF le_rfl).aestronglyMeasurable

theorem ta_ind_integral {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (Y : Ω → ℝ)
    (hY : Measurable Y) (r : ℝ) :
    ∫ ω, (if r ≤ Y ω then (1 : ℝ) else 0) ∂P = (P {ω | r ≤ Y ω}).toReal := by
  have hS : MeasurableSet {ω | r ≤ Y ω} := measurableSet_le measurable_const hY
  have e : (fun ω => if r ≤ Y ω then (1 : ℝ) else 0) = Set.indicator {ω | r ≤ Y ω} 1 := by
    funext ω; simp [Set.indicator_apply]
  rw [e, integral_indicator_one hS, measureReal_def]

/-! ## The derivative of `H` by dominated convergence -/

theorem ta_deriv {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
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
theorem ta_packing_lip (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (s t : ℝ) (n : ℕ) :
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
theorem ta_packing_nonneg (m : ℕ) (hm : 1 ≤ m) (d y : ℕ → ℝ) (n : ℕ) :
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
theorem ta_packing_zero_nonpos (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ t, 0 ≤ d t)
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
theorem ta_bd1 (R s Y r : ℝ) (h0 : 0 ≤ R) (h1 : R ≤ s) :
    ‖R * (if r ≤ Y then (1 : ℝ) else 0)‖ ≤ s := by
  split_ifs with hY
  · rw [mul_one, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  · rw [mul_zero, norm_zero]; exact h0.trans h1

theorem ta_bd2 (M Y s r : ℝ) (hM : M = 0 ∨ M = 1) (hsr : s ≤ r) :
    ‖M * min (max 0 (Y - s)) (r - s)‖ ≤ r - s := by
  have hg0 : 0 ≤ min (max 0 (Y - s)) (r - s) := le_min (le_max_left _ _) (by linarith)
  have hg1 : min (max 0 (Y - s)) (r - s) ≤ r - s := min_le_right _ _
  rcases hM with h | h <;> rw [h]
  · rw [zero_mul, norm_zero]; linarith
  · rw [one_mul, Real.norm_eq_abs, abs_of_nonneg hg0]; exact hg1

/-- The deduction scheme: `∑ a_t ≤ ∑ E_t` with `a_t = (R_t + (r - s) M_t - (r - Y_t)⁺)⁺`. -/
theorem ta_select_sum (m L : ℕ) (hm : 1 ≤ m) (R M Y E Z : ℕ → ℝ) (s r : ℝ) (hsr : s ≤ r)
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
        rcases ta_marks_sum (Finset.Ico i (i + m)) M (fun j _ => hM j)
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
theorem ta_pointwise (R M Y : ℝ) (s r : ℝ) (hsr : s ≤ r) (hR : 0 ≤ R) (hM : M = 0 ∨ M = 1) :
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

theorem ta_select (m L : ℕ) (hm : 1 ≤ m) (R M Y E Z : ℕ → ℝ) (s r : ℝ) (hsr : s ≤ r)
    (hE : ∀ t, 0 ≤ E t) (hR : ∀ t, 0 ≤ R t) (hM : ∀ t, M t = 0 ∨ M t = 1)
    (hout : ∀ t, L < t + m → R t = 0 ∧ M t = 0)
    (hsep : ∀ t t', t < t' → t' < t + m → M t = 1 → M t' = 0)
    (hid : ∀ t, t + m ≤ L → (0 < R t ∨ M t = 1) →
      ∑ j ∈ Finset.Ico t (t + m), R j = s - Z t)
    (hwin : ∀ i, i + m ≤ L → Y i - Z i ≤ ∑ j ∈ Finset.Ico i (i + m), E j) :
    ∑ t ∈ Finset.range L, (R t * (if r ≤ Y t then 1 else 0) +
        M t * min (max 0 (Y t - s)) (r - s))
      ≤ ∑ t ∈ Finset.range L, E t := by
  have h := ta_select_sum m L hm R M Y E Z s r hsr hE hR hM hout hsep hid hwin (L - 0) 0 rfl
  rw [← Finset.range_eq_Ico] at h
  refine le_trans (Finset.sum_le_sum (fun t _ => ?_)) h
  exact ta_pointwise (R t) (M t) (Y t) s r hsr (hR t) (hM t)

theorem ta_R_eq' (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) :
    reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ = taR m L d t σ := by
  rw [ta_R_eq]

theorem ta_rsj (m L : ℕ) (hm : 1 ≤ m) (hL : m ≤ L) (d Y E : ℕ → ℝ)
    (s r : ℝ) (hd : ∀ t, 0 ≤ d t) (hE : ∀ t, 0 ≤ E t) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hwin : ∀ i, i + m ≤ L →
      Y i - ∑ j ∈ Finset.Ico i (i + m), d j ≤ ∑ j ∈ Finset.Ico i (i + m), E j) :
    ∑ t ∈ Finset.range L,
        (reversedFirstExpiry m (L - t) (fun i => d (t + i)) s * (if r ≤ Y t then 1 else 0) +
          reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1) *
            min (max 0 (Y t - s)) (r - s))
      ≤ ∑ t ∈ Finset.range L, E t := by
  have hMd : ∀ t, reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1) =
      derivWithin (taR m L d t) (Set.Ici s) s := by
    intro t
    unfold reversedFirstMark
    rw [if_pos (lt_add_one s), ta_R_eq]
  have hout : ∀ t, L < t + m → ∀ σ, taR m L d t σ = 0 :=
    fun t ht σ => ta_R_out m L hm d t ht σ
  have hin : ∀ t, t + m ≤ L → ∀ σ, taR m L d t σ =
      max 0 (σ - ∑ j ∈ Finset.range m, d (t + j) -
        ∑ j ∈ Finset.Ico (t + 1) (t + m), taR m L d j σ) :=
    fun t ht σ => ta_R_in m L hm d t ht σ
  have hmk := ta_marks m L hm (taR m L d) (fun t => ∑ j ∈ Finset.range m, d (t + j)) s
    (fun t => reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1)) hMd hout hin
  have hZ : ∀ t, ∑ j ∈ Finset.range m, d (t + j) = ∑ j ∈ Finset.Ico t (t + m), d j := by
    intro t
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine ta_select m L hm (fun t => reversedFirstExpiry m (L - t) (fun i => d (t + i)) s)
    (fun t => reversedFirstMark m (L - t) (fun i => d (t + i)) s (s + 1)) Y E
    (fun t => ∑ j ∈ Finset.Ico t (t + m), d j) s r hsr hE ?_ ?_ ?_ ?_ ?_ ?_
  · intro t
    rw [ta_R_eq']
    rcases Nat.lt_or_ge L (t + m) with ht | ht
    · exact le_of_eq (hout t ht s).symm
    · rw [hin t ht s]; exact le_max_left _ _
  · intro t
    exact (hmk (L - t) t rfl).1
  · intro t ht
    rw [ta_R_eq', hMd, show taR m L d t = fun _ => 0 from funext (hout t ht)]
    simp
  · intro t t' htt' ht'm h1
    exact ((hmk (L - t) t rfl).2.2 h1).2 t' htt' ht'm
  · intro t ht hpos
    simp only [ta_R_eq'] at hpos ⊢
    have hsplit : ∑ j ∈ Finset.Ico t (t + m), taR m L d j s =
        taR m L d t s + ∑ j ∈ Finset.Ico (t + 1) (t + m), taR m L d j s :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega) _
    have hR := hin t ht s
    have hg : 0 ≤ s - ∑ j ∈ Finset.range m, d (t + j) -
        ∑ j ∈ Finset.Ico (t + 1) (t + m), taR m L d j s := by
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

/-! ## Pathwise FIFO facts for the dynamics from an empty store -/

/-- Every bucket of the pre-order stock is nonnegative. -/
lemma ta_preInv_nonneg (m : ℕ) (d y : ℕ → ℝ) : ∀ t k, 0 ≤ preInv m d y t k := by
  intro t
  induction t with
  | zero => intro k; simp [preInv]
  | succ t ih =>
    intro k
    simp only [preInv, ageStock]
    split_ifs
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih _) (le_max_left _ _)
      · exact ih _
    · exact le_rfl

lemma ta_postInv_nonneg (m : ℕ) (d y : ℕ → ℝ) (t k : ℕ) : 0 ≤ postInv m d y t k := by
  unfold postInv postOrder
  split_ifs
  · exact add_nonneg (ta_preInv_nonneg m d y t k) (le_max_left _ _)
  · exact ta_preInv_nonneg m d y t k

lemma ta_expiry_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ expiry m d y t := by
  unfold expiry leftover
  exact le_min (ta_postInv_nonneg m d y t 0) (le_max_left _ _)

lemma ta_stock_nonneg (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) : 0 ≤ stockAfterOrder m d y t :=
  Finset.sum_nonneg (fun k _ => ta_postInv_nonneg m d y t k)

/-- FIFO partial sums: the leftovers of the `K + 1` oldest buckets total
`(v 0 + ⋯ + v K - d)⁺`. -/
lemma ta_fifo_sum (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (d : ℝ) (hd : 0 ≤ d) (K : ℕ) :
    ∑ i ∈ Finset.range (K + 1), leftover v d i
      = max 0 ((∑ i ∈ Finset.range (K + 1), v i) - d) := by
  induction K with
  | zero =>
    simp only [zero_add, Finset.sum_range_one, leftover]
    exact min_eq_right (max_le (hv 0) (by linarith))
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold leftover
    rw [Finset.sum_range_succ (fun j => v j) (K + 1)]
    have hvK := hv (K + 1)
    rcases le_total d (∑ i ∈ Finset.range (K + 1), v i) with h | h
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left (by linarith)]
      ring
    · rw [max_eq_left (by linarith), min_eq_right (max_le hvK (by linarith)), zero_add]

lemma ta_postOrder_ne (m : ℕ) (x : ℕ → ℝ) (r : ℝ) (k : ℕ) (hk : k ≠ m - 1) :
    postOrder m x r k = x k := by
  simp [postOrder, hk]

/-- One period of the old-stock recursion. -/
lemma ta_step (m : ℕ) (d y : ℕ → ℝ) (s n : ℕ) (hn : n + 1 ≤ m) (hd : 0 ≤ d s) :
    (∑ k ∈ Finset.range n, postInv m d y (s + 1) k) + expiry m d y s
      = max 0 ((∑ k ∈ Finset.range (n + 1), postInv m d y s k) - d s) := by
  rw [← ta_fifo_sum (postInv m d y s) (ta_postInv_nonneg m d y s) (d s) hd n,
    Finset.sum_range_succ']
  unfold expiry
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  show postOrder m (preInv m d y (s + 1)) (y (s + 1)) k
    = leftover (postOrder m (preInv m d y s) (y s)) (d s) (k + 1)
  rw [ta_postOrder_ne m _ _ k (by omega)]
  simp only [preInv, ageStock, if_pos (show k + 1 < m by omega)]

/-- Old stock: the post-order stock of period `t + j` with at most `m - j` periods of life. -/
noncomputable def ta_old (m : ℕ) (d y : ℕ → ℝ) (t j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m - j), postInv m d y (t + j) k

lemma ta_old_step (m : ℕ) (d y : ℕ → ℝ) (t j : ℕ) (hj : j < m) (hd : 0 ≤ d (t + j)) :
    ta_old m d y t (j + 1) + expiry m d y (t + j) = max 0 (ta_old m d y t j - d (t + j)) := by
  unfold ta_old
  have e1 : t + (j + 1) = t + j + 1 := by ring
  have e2 : m - j = (m - (j + 1)) + 1 := by omega
  rw [e1, e2]
  exact ta_step m d y (t + j) (m - (j + 1)) (by omega) hd

/-- Window lemma: `Y_t - (d_t + ⋯ + d_{t+m-1}) ≤ E_t + ⋯ + E_{t+m-1}`. -/
lemma ta_window (m : ℕ) (d y : ℕ → ℝ) (t : ℕ) (hd : ∀ j < m, 0 ≤ d (t + j)) :
    stockAfterOrder m d y t - ∑ j ∈ Finset.range m, d (t + j)
      ≤ ∑ j ∈ Finset.range m, expiry m d y (t + j) := by
  have key : ∀ J, J ≤ m → ta_old m d y t 0 - ∑ j ∈ Finset.range J, d (t + j)
      ≤ ∑ j ∈ Finset.range J, expiry m d y (t + j) + ta_old m d y t J := by
    intro J
    induction J with
    | zero => intro _; simp
    | succ J ih =>
      intro hJ
      have h1 := ih (by omega)
      have h2 := ta_old_step m d y t J (by omega) (hd J (by omega))
      have h3 := le_max_right 0 (ta_old m d y t J - d (t + J))
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have h0 : ta_old m d y t 0 = stockAfterOrder m d y t := by
    unfold ta_old stockAfterOrder
    simp
  have hm0 : ta_old m d y t m = 0 := by
    unfold ta_old
    simp
  have hk := key m le_rfl
  rw [h0, hm0] at hk
  linarith

/-! ## Demand environments: nonnegativity, products, independence of future demands -/

lemma ta_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

/-- The demands of an environment are almost surely nonnegative. -/
lemma ta_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (ta_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

/-- `μ(D < z*) ≤ p / (p + h)`. -/
theorem ta_box {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    MeasurableSet[F n] {ω | ∀ i < n, D i ω ∈ A i} ∧
      P {ω | ∀ i < n, D i ω ∈ A i} = ∏ i ∈ Finset.range n, μ (A i) := by
  induction n with
  | zero =>
    have e : {ω : Ω | ∀ i < 0, D i ω ∈ A i} = Set.univ := by
      ext ω; simp
    rw [e]
    exact ⟨MeasurableSet.univ, by simp⟩
  | succ n ih =>
    have hset : {ω | ∀ i < n + 1, D i ω ∈ A i} = D n ⁻¹' A n ∩ {ω | ∀ i < n, D i ω ∈ A i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hω
        exact ⟨hω n (by omega), fun i hi => hω i (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h2 i hi
        · exact h1
    rw [hset]
    refine ⟨(hDF n (hA n)).inter (hFmono (Nat.le_succ n) _ ih.1), ?_⟩
    have hDm : Measurable (D n) := (hDF n).mono (hFle (n + 1)) le_rfl
    have hc : MeasurableSet[MeasurableSpace.comap (D n) inferInstance] (D n ⁻¹' A n) :=
      ⟨A n, hA n, rfl⟩
    rw [(Indep_iff _ _ _).1 (hind n) _ _ hc ih.1, ih.2, Finset.prod_range_succ,
      ← Measure.map_apply hDm (hA n), hlaw n, mul_comm]

/-- The first `L` demands have law `μ^L`. -/
theorem ta_law_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (L : ℕ) :
    P.map (fun ω (i : Fin L) => D i ω) = Measure.pi (fun _ : Fin L => μ) := by
  have hDm : ∀ n, Measurable (D n) := fun n => (hDF n).mono (hFle (n + 1)) le_rfl
  have hV : Measurable (fun ω (i : Fin L) => D i ω) := measurable_pi_lambda _ (fun i => hDm i)
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply hV (MeasurableSet.univ_pi hs)]
  set A : ℕ → Set ℝ := fun i => if h : i < L then s ⟨i, h⟩ else Set.univ with hA_def
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    simp only [hA_def]
    split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ
  have hpre : (fun ω (i : Fin L) => D i ω) ⁻¹' Set.univ.pi s = {ω | ∀ i < L, D i ω ∈ A i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, hA_def]
    constructor
    · intro hω i hi
      rw [dif_pos hi]
      exact hω ⟨i, hi⟩
    · intro hω i
      have := hω i i.isLt
      rwa [dif_pos i.isLt] at this
  rw [hpre, (ta_box P μ F hFmono D hDF hFle hind hlaw A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun i => μ (A i)) L]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hA_def, dif_pos i.isLt]

/-- The demands `D_k, ..., D_{k+L-1}` have law `μ^L` in every environment. -/
lemma ta_law_block {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (k L : ℕ) :
    S.P.map (fun ω (j : Fin L) => S.D (k + j) ω) = Measure.pi (fun _ : Fin L => μ) :=
  ta_law_pi S.P μ (fun n => S.𝓕 (k + n)) (fun a b hab => S.𝓕.mono (by omega))
    (fun n => S.D (k + n)) (fun n => (S.meas (k + n)).mono (S.𝓕.mono (by omega)) le_rfl)
    (fun n => S.𝓕.le _) (fun n => S.indep (k + n)) (fun n => S.law (k + n)) L

/-- `P(D_k, ..., D_{k+r-1} < z) = μ(D < z)^r`. -/
theorem ta_indep_sup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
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
  refine IndepSets.indep (sup_le hC hA) hB hp1 (@MeasurableSpace.isPiSystem_measurableSet Ω B)
    hgen (@MeasurableSpace.generateFrom_measurableSet Ω B).symm ?_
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

/-- The σ-algebra of the demands `D_k, ..., D_{k+n-1}`. -/
@[instance_reducible]
noncomputable def ta_G {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : MeasurableSpace S.Ω :=
  ⨆ i ∈ Finset.range n, MeasurableSpace.comap (S.D (k + i)) inferInstance

lemma ta_G_meas {μ : Measure ℝ} (S : DemandEnv μ) (k n i : ℕ) (hi : i < n) :
    Measurable[ta_G S k n] (S.D (k + i)) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Finset.range n) =>
    MeasurableSpace.comap (S.D (k + j)) inferInstance) i (Finset.mem_range.2 hi))

lemma ta_G_le_F {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : ta_G S k n ≤ S.𝓕 (k + n) := by
  refine iSup₂_le (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  exact (S.meas _).comap_le.trans (S.𝓕.mono (by omega))

lemma ta_G_le {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) : ta_G S k n ≤ S.mΩ :=
  (ta_G_le_F S k n).trans (S.𝓕.le _)

/-- Future demands are independent of the past: `σ(D_k, ..., D_{k+n-1}) ⊥ 𝓕_k`. -/
lemma ta_G_indep {μ : Measure ℝ} (S : DemandEnv μ) (k n : ℕ) :
    Indep (ta_G S k n) (S.𝓕 k) S.P := by
  induction n with
  | zero =>
    have e : ta_G S k 0 = ⊥ := by simp [ta_G]
    rw [e]; exact indep_bot_left _
  | succ n ih =>
    have e : ta_G S k (n + 1) =
        MeasurableSpace.comap (S.D (k + n)) inferInstance ⊔ ta_G S k n := by
      simp only [ta_G, Finset.range_add_one, Finset.iSup_insert]
    rw [e]
    have hB : S.𝓕 k ≤ S.𝓕 (k + n) := S.𝓕.mono (by omega)
    refine ta_indep_sup _ _ _ (ta_G_le S k n) (S.𝓕.le _) (ta_D_meas S _).comap_le ih ?_
    exact indep_of_indep_of_le_right (S.indep _) (sup_le (ta_G_le_F S k n) hB)

/-! ## Measurability of the dynamics under a policy -/

lemma ta_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma ta_leftover_meas (k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => leftover z.1 z.2 k) := by
  unfold leftover
  exact ((measurable_pi_apply k).comp measurable_fst).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => (measurable_pi_apply j).comp measurable_fst)).sub
      measurable_snd))

lemma ta_age_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => ageStock m (postOrder m z.1 z.2.1) z.2.2) := by
  have hpo : Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1) :=
    measurable_pi_lambda _ (fun j => (ta_postOrder_meas m j).comp
      (measurable_fst.prodMk measurable_snd.fst))
  refine measurable_pi_lambda _ (fun k => ?_)
  simp only [ageStock]
  split_ifs
  · exact (ta_leftover_meas (k + 1)).comp (hpo.prodMk measurable_snd.snd)
  · exact measurable_const

lemma ta_preInv_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m : ℕ) (t : ℕ) :
    Measurable[T.𝓕 t] (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) := by
  induction t with
  | zero => simp only [preInv]; exact measurable_const
  | succ t ih =>
    simp only [preInv]
    have h1 : Measurable[T.𝓕 (t + 1)]
        (fun ω => preInv m (fun k => T.D k ω) (fun k => π.y k ω) t) :=
      ih.mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    have h2 : Measurable[T.𝓕 (t + 1)] (π.y t) :=
      (π.adapted t).mono (T.𝓕.mono (Nat.le_succ t)) le_rfl
    exact (ta_age_meas m).comp (h1.prodMk (h2.prodMk (T.meas t)))

/-- Stock after ordering in period `i` on environment `T` under policy `π`. -/
noncomputable def ta_Y {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) (ω : T.Ω) :
    ℝ :=
  stockAfterOrder m (fun k => T.D k ω) (fun k => π.y k ω) i

lemma ta_Y_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) :
    Measurable[T.𝓕 i] (ta_Y T π m i) := by
  show Measurable[T.𝓕 i] (fun ω => ∑ k ∈ Finset.range m,
    postOrder m (preInv m (fun k => T.D k ω) (fun k => π.y k ω) i) (π.y i ω) k)
  exact (Finset.measurable_sum _ (fun k _ => ta_postOrder_meas m k)).comp
    ((ta_preInv_meas T π m i).prodMk (π.adapted i))


/-! ## Additional facts: packing congruence and convexity, measurability of the expiry -/

/-- `P_n` only depends on the first `n` demands. -/
theorem ta_packing_congr (m n : ℕ) (d d' y : ℕ → ℝ) (hd : ∀ k < n, d k = d' k) :
    packing m n d y = packing m n d' y := by
  have hW : ∀ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m d y i = ∑ i ∈ J, windowSurplus m d' y i := by
    intro J hJ
    refine Finset.sum_congr rfl (fun i hi => ?_)
    unfold windowSurplus
    congr 1
    refine Finset.sum_congr rfl (fun j hj => hd _ ?_)
    have h1 := hJ.1 i hi
    have h2 := Finset.mem_range.1 hj
    omega
  unfold packing
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, hW J hJ⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, (hW J hJ).symm⟩

/-- `u ↦ P_n(u)` is convex. -/
theorem ta_packing_convex (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (n : ℕ) :
    ConvexOn ℝ Set.univ (fun u : ℝ => packing m n d (fun _ => u)) := by
  have hc := ((packing_recursion m hm d).2.2 n).1
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have := hc.2 (Set.mem_univ (fun _ : ℕ => x)) (Set.mem_univ (fun _ : ℕ => y)) ha hb hab
  have e : (a • (fun _ : ℕ => x) + b • (fun _ : ℕ => y)) = fun _ => a • x + b • y := by
    funext i; simp
  rw [e] at this
  exact this

theorem ta_int_convex {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : ℝ → Ω → ℝ)
    (hI : ∀ u, Integrable (F u) P) (hc : ∀ ω, ConvexOn ℝ Set.univ (fun u => F u ω))
    (k : ℝ) (hk : 0 < k) :
    ConvexOn ℝ Set.univ (fun u => (∫ ω, F u ω ∂P) / k) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have hle : ∫ ω, F (a * x + b * y) ω ∂P ≤ ∫ ω, (a * F x ω + b * F y ω) ∂P := by
    refine integral_mono (hI _) (((hI x).const_mul a).add ((hI y).const_mul b)) (fun ω => ?_)
    have := (hc ω).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    simpa only [smul_eq_mul] using this
  rw [integral_add ((hI x).const_mul a) ((hI y).const_mul b), integral_const_mul,
    integral_const_mul] at hle
  have e : a * ((∫ ω, F x ω ∂P) / k) + b * ((∫ ω, F y ω ∂P) / k) =
      (a * ∫ ω, F x ω ∂P + b * ∫ ω, F y ω ∂P) / k := by ring
  rw [e]
  exact div_le_div_of_nonneg_right hle hk.le

/-- Tangent line below a convex function: `f s + f'₊(s) (r - s) ≤ f r` for `s ≤ r`. -/
lemma ta_convex_tangent (f : ℝ → ℝ) (hf : ConvexOn ℝ Set.univ f) (s r : ℝ) (hsr : s ≤ r) :
    f s + derivWithin f (Set.Ici s) s * (r - s) ≤ f r := by
  rcases eq_or_lt_of_le hsr with heq | hlt
  · subst heq; simp
  · have hd : HasDerivWithinAt f (derivWithin f (Set.Ici s) s) (Set.Ici s) s :=
      (differentiableWithinAt_Ioi_iff_Ici.1 (hf.differentiableWithinAt_Ioi_of_mem_interior
        (by rw [interior_univ]; exact Set.mem_univ s))).hasDerivWithinAt
    have h := hf.le_slope_of_hasDerivWithinAt_Ioi (Set.mem_univ s) (Set.mem_univ r) hlt
      (hd.mono Set.Ioi_subset_Ici_self)
    rw [slope_def_field, le_div_iff₀ (by linarith)] at h
    linarith

lemma ta_int_packing {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m)
    (S : DemandEnv μ) (L : ℕ) (u : ℝ) :
    Integrable (fun ω => packing m L (fun k => S.D k ω) (fun _ => u)) S.P := by
  refine Integrable.of_bound (ta_packing_meas m hm (fun k ω => S.D k ω) u L
    (fun k _ => ta_D_meas S k)).aestronglyMeasurable (L * |u|)
    ((ta_demand_nonneg hμ S).mono (fun ω hω => ?_))
  have h0 : packing m L (fun k => S.D k ω) (fun _ => 0) = 0 :=
    le_antisymm (ta_packing_zero_nonpos m hm _ hω L) (ta_packing_nonneg m hm _ _ L)
  have h1 := ta_packing_lip m hm (fun k => S.D k ω) u 0 L
  rw [h0, sub_zero, sub_zero] at h1
  rw [Real.norm_eq_abs]; exact h1

lemma ta_postOrder_fun_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2) :=
  measurable_pi_lambda _ (fun j => ta_postOrder_meas m j)

lemma ta_stock_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m u : ℕ) :
    Measurable[T.𝓕 u] (fun ω => stockAfterOrder m (fun k => T.D k ω) (fun k => π.y k ω) u) :=
  ta_Y_meas T π m u

lemma ta_E_meas {μ : Measure ℝ} (T : DemandEnv μ) (π : Policy T) (m i : ℕ) :
    Measurable (fun ω => expiry m (fun k => T.D k ω) (fun k => π.y k ω) i) := by
  have h1 : Measurable[T.𝓕 i] (fun ω => postInv m (fun k => T.D k ω) (fun k => π.y k ω) i) :=
    (ta_postOrder_fun_meas m).comp ((ta_preInv_meas T π m i).prodMk (π.adapted i))
  exact (ta_leftover_meas 0).comp ((h1.mono (T.𝓕.le i) le_rfl).prodMk (ta_D_meas T i))

/-- Bounds for the capped excess `min ((Y - s)⁺, r - s)`. -/
lemma ta_min_bounds {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y) (s r : ℝ) (hsr : s ≤ r) :
    Integrable (fun ω => min (max 0 (Y ω - s)) (r - s)) P ∧
      0 ≤ ∫ ω, min (max 0 (Y ω - s)) (r - s) ∂P ∧
      ∫ ω, min (max 0 (Y ω - s)) (r - s) ∂P ≤ r - s := by
  have hmeas : Measurable (fun ω => min (max 0 (Y ω - s)) (r - s)) :=
    (measurable_const.max (hY.sub measurable_const)).min measurable_const
  have hb : ∀ ω, 0 ≤ min (max 0 (Y ω - s)) (r - s) ∧ min (max 0 (Y ω - s)) (r - s) ≤ r - s :=
    fun ω => ⟨le_min (le_max_left _ _) (by linarith), min_le_right _ _⟩
  have hi : Integrable (fun ω => min (max 0 (Y ω - s)) (r - s)) P :=
    Integrable.of_bound hmeas.aestronglyMeasurable (r - s) (ae_of_all _ (fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb ω).1]; exact (hb ω).2))
  refine ⟨hi, integral_nonneg (fun ω => (hb ω).1), ?_⟩
  have := integral_mono hi (integrable_const (r - s)) (fun ω => (hb ω).2)
  rwa [integral_const, probReal_univ, smul_eq_mul, one_mul] at this

/-! ## The law of a block of demands does not depend on where it starts -/

lemma ta_block_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (n a b : ℕ)
    (F : (Fin n → ℝ) → ℝ) (hF : Measurable F) :
    ∫ ω, F (fun i => S.D (a + i) ω) ∂S.P = ∫ ω, F (fun i => S.D (b + i) ω) ∂S.P := by
  have hVa : Measurable (fun ω (i : Fin n) => S.D (a + i) ω) :=
    measurable_pi_lambda _ (fun i => ta_D_meas S _)
  have hVb : Measurable (fun ω (i : Fin n) => S.D (b + i) ω) :=
    measurable_pi_lambda _ (fun i => ta_D_meas S _)
  rw [← integral_map hVa.aemeasurable hF.aestronglyMeasurable,
    ← integral_map hVb.aemeasurable hF.aestronglyMeasurable,
    ta_law_block S a n, ta_law_block S b n]

/-- Extension of a vector of `n` demands by zeros. -/
noncomputable def ta_ext (n : ℕ) (v : Fin n → ℝ) : ℕ → ℝ :=
  fun i => if h : i < n then v ⟨i, h⟩ else 0

lemma ta_ext_meas (n k : ℕ) : Measurable (fun v : Fin n → ℝ => ta_ext n v k) := by
  unfold ta_ext
  by_cases hk : k < n
  · simp only [hk, dite_true]; exact measurable_pi_apply _
  · simp only [hk, dite_false]; exact measurable_const

lemma ta_rfe_congr (m n : ℕ) (d d' : ℕ → ℝ) (hd : ∀ k < n, d k = d' k) :
    reversedFirstExpiry m n d = reversedFirstExpiry m n d' := by
  funext σ
  unfold reversedFirstExpiry
  rw [ta_packing_congr m n d d' _ hd, ta_packing_congr m (n - 1) (fun i => d (i + 1))
    (fun i => d' (i + 1)) _ (fun k hk => hd (k + 1) (by omega))]

lemma ta_ext_agree {Ω : Type*} (D : ℕ → Ω → ℝ) (n c : ℕ) (ω : Ω) :
    ∀ k < n, (fun i => D (c + i) ω) k = ta_ext n (fun i : Fin n => D (c + i) ω) k := by
  intro k hk
  simp [ta_ext, hk]

lemma ta_R_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m)
    (S : DemandEnv μ) (n a b : ℕ) (s : ℝ) :
    ∫ ω, reversedFirstExpiry m n (fun i => S.D (a + i) ω) s ∂S.P =
      ∫ ω, reversedFirstExpiry m n (fun i => S.D (b + i) ω) s ∂S.P := by
  have hext : ∀ c ω, reversedFirstExpiry m n (fun i => S.D (c + i) ω) s =
      reversedFirstExpiry m n (ta_ext n (fun i : Fin n => S.D (c + i) ω)) s := by
    intro c ω
    rw [ta_rfe_congr m n (fun i => S.D (c + i) ω) (ta_ext n (fun i : Fin n => S.D (c + i) ω))
      (ta_ext_agree S.D n c ω)]
  have hF : Measurable (fun v : Fin n → ℝ => reversedFirstExpiry m n (ta_ext n v) s) :=
    ta_R_meas m hm (fun k v => ta_ext n v k) n (fun k _ => ta_ext_meas n k) s
  simp only [hext]
  exact ta_block_shift S n a b _ hF

lemma ta_M_shift {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℕ) (hm : 1 ≤ m)
    (S : DemandEnv μ) (n a b : ℕ) (s : ℝ) :
    ∫ ω, reversedFirstMark m n (fun i => S.D (a + i) ω) s (s + 1) ∂S.P =
      ∫ ω, reversedFirstMark m n (fun i => S.D (b + i) ω) s (s + 1) ∂S.P := by
  have hext : ∀ c ω, reversedFirstMark m n (fun i => S.D (c + i) ω) s (s + 1) =
      reversedFirstMark m n (ta_ext n (fun i : Fin n => S.D (c + i) ω)) s (s + 1) := by
    intro c ω
    unfold reversedFirstMark
    rw [ta_rfe_congr m n (fun i => S.D (c + i) ω) (ta_ext n (fun i : Fin n => S.D (c + i) ω))
      (ta_ext_agree S.D n c ω)]
  have hF : Measurable (fun v : Fin n → ℝ => reversedFirstMark m n (ta_ext n v) s (s + 1)) :=
    ta_M_meas m hm (fun k v => ta_ext n v k) n (fun k _ => ta_ext_meas n k) s
  simp only [hext]
  exact ta_block_shift S n a b _ hF

/-! ## One block of `L` dates -/

/-- Mean expiry `E R_t` of the reversed store on date `t` of a block. -/
noncomputable def ta_rho {μ : Measure ℝ} (m L : ℕ) (S : DemandEnv μ) (s : ℝ) (t : ℕ) : ℝ :=
  ∫ ω, reversedFirstExpiry m (L - t) (fun i => S.D (t + i) ω) s ∂S.P

/-- Mean mark `E M_t` of the reversed store on date `t` of a block. -/
noncomputable def ta_kappa {μ : Measure ℝ} (m L : ℕ) (S : DemandEnv μ) (s : ℝ) (t : ℕ) : ℝ :=
  ∫ ω, reversedFirstMark m (L - t) (fun i => S.D (t + i) ω) s (s + 1) ∂S.P

/-- `P(Y_u ≥ r)`. -/
noncomputable def ta_pp {μ : Measure ℝ} (m : ℕ) (S : DemandEnv μ) (π : Policy S) (r : ℝ)
    (u : ℕ) : ℝ :=
  (S.P {ω | r ≤ stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) u}).toReal

/-- `E min ((Y_u - s)⁺, r - s)`. -/
noncomputable def ta_mm {μ : Measure ℝ} (m : ℕ) (S : DemandEnv μ) (π : Policy S) (s r : ℝ)
    (u : ℕ) : ℝ :=
  ∫ ω, min (max 0 (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) u - s)) (r - s) ∂S.P

/-- `E E_u` in `[0, ∞]`. -/
noncomputable def ta_a {μ : Measure ℝ} (m : ℕ) (S : DemandEnv μ) (π : Policy S) (u : ℕ) :
    ℝ≥0∞ :=
  ∫⁻ ω, ENNReal.ofReal (expiry m (fun k => S.D k ω) (fun k => π.y k ω) u) ∂S.P

/-- Expected (B.3) on the block of dates `j, ..., j + L - 1`. -/
lemma ta_block {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0) (m : ℕ)
    (hm : 1 ≤ m) (S : DemandEnv μ) (π : Policy S) (L : ℕ) (hL : m ≤ L) (s r : ℝ) (hs : 0 ≤ s)
    (hsr : s ≤ r) (j : ℕ) :
    ENNReal.ofReal (∑ t ∈ Finset.range L,
        (ta_rho m L S s t * ta_pp m S π r (j + t) + ta_kappa m L S s t * ta_mm m S π s r (j + t)))
      ≤ ∑ t ∈ Finset.range L, ta_a m S π (j + t) := by
  have hnn := ta_demand_nonneg hμ S
  -- measurability for the future demands and for `𝓕_{j+t}`
  have hRG : ∀ t, Measurable[ta_G S (j + t) (L - t)]
      (fun ω => reversedFirstExpiry m (L - t) (fun i => S.D (j + t + i) ω) s) := fun t =>
    ta_R_meas m hm (fun i ω => S.D (j + t + i) ω) (L - t)
      (fun k hk => ta_G_meas S (j + t) (L - t) k hk) s
  have hMG : ∀ t, Measurable[ta_G S (j + t) (L - t)]
      (fun ω => reversedFirstMark m (L - t) (fun i => S.D (j + t + i) ω) s (s + 1)) := fun t =>
    ta_M_meas m hm (fun i ω => S.D (j + t + i) ω) (L - t)
      (fun k hk => ta_G_meas S (j + t) (L - t) k hk) s
  have hRm : ∀ t, Measurable
      (fun ω => reversedFirstExpiry m (L - t) (fun i => S.D (j + t + i) ω) s) :=
    fun t => (hRG t).mono (ta_G_le S _ _) le_rfl
  have hMm : ∀ t, Measurable
      (fun ω => reversedFirstMark m (L - t) (fun i => S.D (j + t + i) ω) s (s + 1)) :=
    fun t => (hMG t).mono (ta_G_le S _ _) le_rfl
  have hφ : Measurable (fun y : ℝ => if r ≤ y then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Ici measurable_const measurable_const
  have hψ : Measurable (fun y : ℝ => min (max 0 (y - s)) (r - s)) :=
    (measurable_const.max (measurable_id.sub_const s)).min measurable_const
  have hIF : ∀ t, Measurable[S.𝓕 (j + t)] (fun ω =>
      if r ≤ stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) then (1 : ℝ)
      else 0) :=
    fun t => hφ.comp (ta_stock_meas S π m (j + t))
  have hJF : ∀ t, Measurable[S.𝓕 (j + t)] (fun ω =>
      min (max 0 (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) - s))
        (r - s)) :=
    fun t => hψ.comp (ta_stock_meas S π m (j + t))
  have hIm : ∀ t, Measurable (fun ω =>
      if r ≤ stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) then (1 : ℝ)
      else 0) :=
    fun t => (hIF t).mono (S.𝓕.le _) le_rfl
  have hJm : ∀ t, Measurable (fun ω =>
      min (max 0 (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) - s))
        (r - s)) :=
    fun t => (hJF t).mono (S.𝓕.le _) le_rfl
  -- pathwise facts
  have hM01 : ∀ t ω,
      reversedFirstMark m (L - t) (fun i => S.D (j + t + i) ω) s (s + 1) = 0 ∨
        reversedFirstMark m (L - t) (fun i => S.D (j + t + i) ω) s (s + 1) = 1 :=
    fun t ω => (ta_mark_facts m hm (L - t) _ s).1
  have hR0 : ∀ t ω, 0 ≤ reversedFirstExpiry m (L - t) (fun i => S.D (j + t + i) ω) s :=
    fun t ω => ta_R_nonneg m hm _ _ s
  have hRs : ∀ t, ∀ᵐ ω ∂S.P,
      reversedFirstExpiry m (L - t) (fun i => S.D (j + t + i) ω) s ≤ s :=
    fun t => hnn.mono (fun ω hω => ta_R_le m hm _ _ (fun k => hω _) s hs)
  -- integrability
  have hRI : ∀ t, Integrable (fun ω =>
      reversedFirstExpiry m (L - t) (fun i => S.D (j + t + i) ω) s *
        (if r ≤ stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) then 1
          else 0)) S.P :=
    fun t => Integrable.of_bound ((hRm t).mul (hIm t)).aestronglyMeasurable s
      ((hRs t).mono (fun ω hω => ta_bd1 _ _ _ _ (hR0 t ω) hω))
  have hMJ : ∀ t, Integrable (fun ω =>
      reversedFirstMark m (L - t) (fun i => S.D (j + t + i) ω) s (s + 1) *
        min (max 0 (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) - s))
          (r - s)) S.P :=
    fun t => Integrable.of_bound ((hMm t).mul (hJm t)).aestronglyMeasurable (r - s)
      (ae_of_all _ (fun ω => ta_bd2 _ _ _ _ (hM01 t ω) hsr))
  have hterm_int : ∀ t ∈ Finset.range L, Integrable (fun ω =>
      reversedFirstExpiry m (L - t) (fun i => S.D (j + t + i) ω) s *
          (if r ≤ stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) then 1
            else 0) +
        reversedFirstMark m (L - t) (fun i => S.D (j + t + i) ω) s (s + 1) *
          min (max 0 (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) - s))
            (r - s)) S.P :=
    fun t _ => (hRI t).add (hMJ t)
  -- the expectation of the charged sum, term by term
  have hE : ∫ ω, ∑ t ∈ Finset.range L,
      (reversedFirstExpiry m (L - t) (fun i => S.D (j + t + i) ω) s *
          (if r ≤ stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) then 1
            else 0) +
        reversedFirstMark m (L - t) (fun i => S.D (j + t + i) ω) s (s + 1) *
          min (max 0 (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) - s))
            (r - s)) ∂S.P
      = ∑ t ∈ Finset.range L,
        (ta_rho m L S s t * ta_pp m S π r (j + t) + ta_kappa m L S s t * ta_mm m S π s r (j + t)) := by
    rw [integral_finsetSum _ hterm_int]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [integral_add (hRI t) (hMJ t),
      ta_integral_mul _ _ (ta_G_indep S (j + t) (L - t)) (ta_G_le S _ _) (S.𝓕.le _) _ _
        (hRG t) (hIF t),
      ta_integral_mul _ _ (ta_G_indep S (j + t) (L - t)) (ta_G_le S _ _) (S.𝓕.le _) _ _
        (hMG t) (hJF t),
      ta_ind_integral S.P _ ((ta_stock_meas S π m (j + t)).mono (S.𝓕.le _) le_rfl) r,
      ta_R_shift m hm S (L - t) (j + t) t s, ta_M_shift m hm S (L - t) (j + t) t s]
    rfl
  -- pathwise inequality (B.3) on the block
  have hpath : ∀ᵐ ω ∂S.P, ∑ t ∈ Finset.range L,
      (reversedFirstExpiry m (L - t) (fun i => S.D (j + t + i) ω) s *
          (if r ≤ stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) then 1
            else 0) +
        reversedFirstMark m (L - t) (fun i => S.D (j + t + i) ω) s (s + 1) *
          min (max 0 (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) - s))
            (r - s))
      ≤ ∑ t ∈ Finset.range L, expiry m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) := by
    filter_upwards [hnn] with ω hω
    have h := ta_rsj m L hm hL (fun i => S.D (j + i) ω)
      (fun i => stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + i))
      (fun i => expiry m (fun k => S.D k ω) (fun k => π.y k ω) (j + i)) s r (fun t => hω _)
      (fun t => ta_expiry_nonneg m _ _ _) hs hsr (fun i _ => by
        have hw := ta_window m (fun k => S.D k ω) (fun k => π.y k ω) (j + i) (fun l _ => hω _)
        rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        simp only [← Nat.add_assoc]
        exact hw)
    simp only [← Nat.add_assoc] at h
    exact h
  have hf0 : ∀ ω, 0 ≤ ∑ t ∈ Finset.range L,
      (reversedFirstExpiry m (L - t) (fun i => S.D (j + t + i) ω) s *
          (if r ≤ stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) then 1
            else 0) +
        reversedFirstMark m (L - t) (fun i => S.D (j + t + i) ω) s (s + 1) *
          min (max 0 (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) (j + t) - s))
            (r - s)) := by
    intro ω
    refine Finset.sum_nonneg (fun t _ => add_nonneg ?_ ?_)
    · refine mul_nonneg (hR0 t ω) ?_
      split_ifs <;> norm_num
    · refine mul_nonneg ?_ (le_min (le_max_left _ _) (by linarith))
      rcases hM01 t ω with h0 | h1
      · rw [h0]
      · rw [h1]; norm_num
  rw [← hE, ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ hterm_int)
    (ae_of_all _ hf0)]
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (∑ t ∈ Finset.range L,
          expiry m (fun k => S.D k ω) (fun k => π.y k ω) (j + t)) ∂S.P :=
        lintegral_mono_ae (hpath.mono (fun ω hω => ENNReal.ofReal_le_ofReal hω))
    _ = ∫⁻ ω, ∑ t ∈ Finset.range L,
          ENNReal.ofReal (expiry m (fun k => S.D k ω) (fun k => π.y k ω) (j + t)) ∂S.P := by
        congr 1; funext ω
        exact ENNReal.ofReal_sum_of_nonneg (fun t _ => ta_expiry_nonneg m _ _ _)
    _ = ∑ t ∈ Finset.range L, ta_a m S π (j + t) :=
        lintegral_finsetSum _ (fun t _ => ENNReal.measurable_ofReal.comp (ta_E_meas S π m _))

/-! ## Summing over the block starts -/

/-- `∑_{u<n} f u ≤ ∑_{j<n} f (j + t) + t c` when `0 ≤ f ≤ c`. -/
lemma ta_shift_sum (f : ℕ → ℝ) (c : ℝ) (hf0 : ∀ u, 0 ≤ f u) (hfc : ∀ u, f u ≤ c) (n t : ℕ) :
    ∑ u ∈ Finset.range n, f u ≤ ∑ j ∈ Finset.range n, f (j + t) + t * c := by
  have h1 : ∑ u ∈ Finset.range n, f u ≤ ∑ u ∈ Finset.range (t + n), f u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun u _ _ => hf0 u)
  rw [Finset.sum_range_add] at h1
  have h2 : ∑ u ∈ Finset.range t, f u ≤ t * c := by
    calc ∑ u ∈ Finset.range t, f u ≤ ∑ _u ∈ Finset.range t, c :=
          Finset.sum_le_sum (fun u _ => hfc u)
      _ = t * c := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h3 : ∑ x ∈ Finset.range n, f (t + x) = ∑ j ∈ Finset.range n, f (j + t) :=
    Finset.sum_congr rfl (fun j _ => by rw [Nat.add_comm])
  linarith

/-- Each date `u` is covered by at most `L` pairs `(j, t)` with `j < n`, `t < L`. -/
lemma ta_regroup (a : ℕ → ℝ≥0∞) (n L : ℕ) :
    ∑ j ∈ Finset.range n, ∑ t ∈ Finset.range L, a (j + t)
      ≤ (L : ℝ≥0∞) * ∑ u ∈ Finset.range (n + L), a u := by
  rw [Finset.sum_comm]
  calc ∑ t ∈ Finset.range L, ∑ j ∈ Finset.range n, a (j + t)
      ≤ ∑ _t ∈ Finset.range L, ∑ u ∈ Finset.range (n + L), a u := by
        refine Finset.sum_le_sum (fun t ht => ?_)
        have ht' := Finset.mem_range.1 ht
        calc ∑ j ∈ Finset.range n, a (j + t) = ∑ j ∈ Finset.range n, a (t + j) :=
              Finset.sum_congr rfl (fun j _ => by rw [Nat.add_comm])
          _ ≤ ∑ u ∈ Finset.range t, a u + ∑ j ∈ Finset.range n, a (t + j) := le_add_self
          _ = ∑ u ∈ Finset.range (t + n), a u := (Finset.sum_range_add _ _ _).symm
          _ ≤ ∑ u ∈ Finset.range (n + L), a u :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    _ = (L : ℝ≥0∞) * ∑ u ∈ Finset.range (n + L), a u := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- The real-number regrouping of the summed block inequalities. -/
lemma ta_real (n L : ℕ) (k Hs Hd Hr c : ℝ) (ρ κ pp mm : ℕ → ℝ)
    (hρ : ∀ t, 0 ≤ ρ t) (hκ : ∀ t, 0 ≤ κ t)
    (hpp0 : ∀ u, 0 ≤ pp u) (hpp1 : ∀ u, pp u ≤ 1) (hmm0 : ∀ u, 0 ≤ mm u)
    (hmmc : ∀ u, mm u ≤ c)
    (hρs : ∑ t ∈ Finset.range L, ρ t = k * Hs) (hκs : ∑ t ∈ Finset.range L, κ t = k * Hd)
    (hconv : Hs + Hd * c ≤ Hr) (hk : 0 ≤ k) :
    k * (Hs * ∑ u ∈ Finset.range n, pp u + Hd * ∑ u ∈ Finset.range n, mm u)
      ≤ ∑ j ∈ Finset.range n, ∑ t ∈ Finset.range L, (ρ t * pp (j + t) + κ t * mm (j + t))
        + k * L * Hr := by
  have e : ∑ j ∈ Finset.range n, ∑ t ∈ Finset.range L, (ρ t * pp (j + t) + κ t * mm (j + t)) =
      ∑ t ∈ Finset.range L, (ρ t * ∑ j ∈ Finset.range n, pp (j + t) +
        κ t * ∑ j ∈ Finset.range n, mm (j + t)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [e]
  have hc0 : 0 ≤ c := (hmm0 0).trans (hmmc 0)
  have hterm : ∀ t ∈ Finset.range L,
      ρ t * (∑ u ∈ Finset.range n, pp u - L) + κ t * (∑ u ∈ Finset.range n, mm u - L * c) ≤
      ρ t * ∑ j ∈ Finset.range n, pp (j + t) + κ t * ∑ j ∈ Finset.range n, mm (j + t) := by
    intro t ht
    have htL : (t : ℝ) ≤ L := by exact_mod_cast (Finset.mem_range.1 ht).le
    have h1 := ta_shift_sum pp 1 hpp0 hpp1 n t
    have h2 := ta_shift_sum mm c hmm0 hmmc n t
    have h3 : ∑ u ∈ Finset.range n, pp u - L ≤ ∑ j ∈ Finset.range n, pp (j + t) := by
      nlinarith
    have h4 : ∑ u ∈ Finset.range n, mm u - L * c ≤ ∑ j ∈ Finset.range n, mm (j + t) := by
      nlinarith
    exact add_le_add (mul_le_mul_of_nonneg_left h3 (hρ t)) (mul_le_mul_of_nonneg_left h4 (hκ t))
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hρs, hκs] at hsum
  have hk' : 0 ≤ k * L := mul_nonneg hk (Nat.cast_nonneg L)
  have := mul_le_mul_of_nonneg_left hconv hk'
  nlinarith

/-! ## Main result -/

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : μ (Set.Iio 0) = 0) (m : ℕ) (hm : 1 ≤ m) (S : DemandEnv μ) (π : Policy S)
    (L : ℕ) (hL : m ≤ L) (H : ℝ → ℝ)
    (hH : ∀ u : ℝ, H u =
      (∫ ω, packing m L (fun k => S.D k ω) (fun _ => u) ∂S.P) / ((L - m + 1 : ℕ) : ℝ))
    (n : ℕ) (s r : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) :
    ENNReal.ofReal (H s * ∑ u ∈ Finset.range n,
          (S.P {ω | r ≤ stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) u}).toReal +
        derivWithin H (Set.Ici s) s * ∑ u ∈ Finset.range n,
          ∫ ω, min (max 0 (stockAfterOrder m (fun k => S.D k ω) (fun k => π.y k ω) u - s))
            (r - s) ∂S.P)
      ≤ ENNReal.ofReal ((L : ℝ) / ((L - m + 1 : ℕ) : ℝ)) *
          ∑ u ∈ Finset.range (n + L),
            ∫⁻ ω, ENNReal.ofReal (expiry m (fun k => S.D k ω) (fun k => π.y k ω) u) ∂S.P
        + ENNReal.ofReal ((L : ℝ) * H r) := by
  show ENNReal.ofReal (H s * ∑ u ∈ Finset.range n, ta_pp m S π r u +
      derivWithin H (Set.Ici s) s * ∑ u ∈ Finset.range n, ta_mm m S π s r u)
    ≤ ENNReal.ofReal ((L : ℝ) / ((L - m + 1 : ℕ) : ℝ)) *
        ∑ u ∈ Finset.range (n + L), ta_a m S π u + ENNReal.ofReal ((L : ℝ) * H r)
  have hk : (0 : ℝ) < ((L - m + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos _)
  have hnn := ta_demand_nonneg hμ S
  -- the reversed stores of the first block
  have hRint : ∀ t, Integrable
      (fun ω => reversedFirstExpiry m (L - t) (fun i => S.D (t + i) ω) s) S.P := by
    intro t
    refine Integrable.of_bound (ta_R_meas m hm (fun i ω => S.D (t + i) ω) (L - t)
      (fun k _ => ta_D_meas S _) s).aestronglyMeasurable s (hnn.mono (fun ω hω => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (ta_R_nonneg m hm _ _ s)]
    exact ta_R_le m hm _ _ (fun k => hω _) s hs
  have hMint : ∀ t, Integrable
      (fun ω => reversedFirstMark m (L - t) (fun i => S.D (t + i) ω) s (s + 1)) S.P := by
    intro t
    refine Integrable.of_bound (ta_M_meas m hm (fun i ω => S.D (t + i) ω) (L - t)
      (fun k _ => ta_D_meas S _) s).aestronglyMeasurable 1 (ae_of_all _ (fun ω => ?_))
    rcases (ta_mark_facts m hm (L - t) (fun i => S.D (t + i) ω) s).1 with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have hρ0 : ∀ t, 0 ≤ ta_rho m L S s t :=
    fun t => integral_nonneg (fun ω => ta_R_nonneg m hm _ _ s)
  have hκ0 : ∀ t, 0 ≤ ta_kappa m L S s t := by
    intro t
    refine integral_nonneg (fun ω => ?_)
    rcases (ta_mark_facts m hm (L - t) (fun i => S.D (t + i) ω) s).1 with h0 | h1
    · show 0 ≤ reversedFirstMark m (L - t) (fun i => S.D (t + i) ω) s (s + 1)
      rw [h0]
    · show 0 ≤ reversedFirstMark m (L - t) (fun i => S.D (t + i) ω) s (s + 1)
      rw [h1]; norm_num
  -- the packing value and its right derivative
  have hPint : ∀ u : ℝ, Integrable (fun ω => packing m L (fun k => S.D k ω) (fun _ => u)) S.P :=
    fun u => ta_int_packing hμ m hm S L u
  have hρs : ∑ t ∈ Finset.range L, ta_rho m L S s t = ((L - m + 1 : ℕ) : ℝ) * H s := by
    unfold ta_rho
    rw [← integral_finsetSum _ (fun t _ => hRint t)]
    have e : (fun ω => ∑ t ∈ Finset.range L,
        reversedFirstExpiry m (L - t) (fun i => S.D (t + i) ω) s) =
        fun ω => packing m L (fun k => S.D k ω) (fun _ => s) := by
      funext ω; exact ta_sum_R m hm L (fun k => S.D k ω) s
    rw [e, hH s]; field_simp
  have hderiv := ta_deriv S.P (fun u ω => packing m L (fun k => S.D k ω) (fun _ => u))
    (fun ω => ∑ t ∈ Finset.range L,
      reversedFirstMark m (L - t) (fun i => S.D (t + i) ω) s (s + 1))
    L _ hk.ne' H s hH
    (fun u => ta_packing_meas m hm (fun k ω => S.D k ω) u L (fun k _ => ta_D_meas S k))
    hPint (fun u ω => ta_packing_lip m hm _ u s L)
    (fun ω => ta_slope_lim m hm L (fun k => S.D k ω) s)
  have hκs : ∑ t ∈ Finset.range L, ta_kappa m L S s t =
      ((L - m + 1 : ℕ) : ℝ) * derivWithin H (Set.Ici s) s := by
    unfold ta_kappa
    rw [hderiv, ← integral_finsetSum _ (fun t _ => hMint t)]; field_simp
  -- convexity of `H`: `H s + H'(s) (r - s) ≤ H r`
  have hconv : ConvexOn ℝ Set.univ H := by
    have e : H = fun u =>
        (∫ ω, packing m L (fun k => S.D k ω) (fun _ => u) ∂S.P) / ((L - m + 1 : ℕ) : ℝ) :=
      funext hH
    rw [e]
    exact ta_int_convex S.P (fun u ω => packing m L (fun k => S.D k ω) (fun _ => u)) hPint
      (fun ω => ta_packing_convex m hm _ L) _ hk
  have htan := ta_convex_tangent H hconv s r hsr
  -- bounds on the stock terms
  have hpp0 : ∀ u, 0 ≤ ta_pp m S π r u := fun u => ENNReal.toReal_nonneg
  have hpp1 : ∀ u, ta_pp m S π r u ≤ 1 := fun u => measureReal_le_one
  have hmmb : ∀ u, 0 ≤ ta_mm m S π s r u ∧ ta_mm m S π s r u ≤ r - s := fun u =>
    (ta_min_bounds S.P _ ((ta_stock_meas S π m u).mono (S.𝓕.le u) le_rfl) s r hsr).2
  -- the block inequalities, summed over the block starts `j < n`
  have hX0 : ∀ j, 0 ≤ ∑ t ∈ Finset.range L,
      (ta_rho m L S s t * ta_pp m S π r (j + t) + ta_kappa m L S s t * ta_mm m S π s r (j + t)) :=
    fun j => Finset.sum_nonneg (fun t _ => add_nonneg (mul_nonneg (hρ0 t) (hpp0 _))
      (mul_nonneg (hκ0 t) (hmmb _).1))
  have hsumX : ENNReal.ofReal (∑ j ∈ Finset.range n, ∑ t ∈ Finset.range L,
      (ta_rho m L S s t * ta_pp m S π r (j + t) + ta_kappa m L S s t * ta_mm m S π s r (j + t)))
      ≤ (L : ℝ≥0∞) * ∑ u ∈ Finset.range (n + L), ta_a m S π u := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => hX0 j)]
    exact (Finset.sum_le_sum (fun j _ => ta_block hμ m hm S π L hL s r hs hsr j)).trans
      (ta_regroup _ n L)
  have hreal := ta_real n L ((L - m + 1 : ℕ) : ℝ) (H s) (derivWithin H (Set.Ici s) s) (H r)
    (r - s) (ta_rho m L S s) (ta_kappa m L S s) (ta_pp m S π r) (ta_mm m S π s r)
    hρ0 hκ0 hpp0 hpp1 (fun u => (hmmb u).1) (fun u => (hmmb u).2) hρs hκs htan hk.le
  -- divide by `k`
  set X := ∑ j ∈ Finset.range n, ∑ t ∈ Finset.range L,
      (ta_rho m L S s t * ta_pp m S π r (j + t) + ta_kappa m L S s t * ta_mm m S π s r (j + t))
    with hX_def
  have hX0' : 0 ≤ X := Finset.sum_nonneg (fun j _ => hX0 j)
  have hdiv : H s * ∑ u ∈ Finset.range n, ta_pp m S π r u +
      derivWithin H (Set.Ici s) s * ∑ u ∈ Finset.range n, ta_mm m S π s r u
      ≤ (1 / ((L - m + 1 : ℕ) : ℝ)) * X + (L : ℝ) * H r := by
    rw [← mul_le_mul_iff_of_pos_left hk]
    have e : ((L - m + 1 : ℕ) : ℝ) * ((1 / ((L - m + 1 : ℕ) : ℝ)) * X + (L : ℝ) * H r) =
        X + ((L - m + 1 : ℕ) : ℝ) * L * H r := by
      field_simp
    rw [e]
    exact hreal
  calc ENNReal.ofReal (H s * ∑ u ∈ Finset.range n, ta_pp m S π r u +
        derivWithin H (Set.Ici s) s * ∑ u ∈ Finset.range n, ta_mm m S π s r u)
      ≤ ENNReal.ofReal ((1 / ((L - m + 1 : ℕ) : ℝ)) * X + (L : ℝ) * H r) :=
        ENNReal.ofReal_le_ofReal hdiv
    _ ≤ ENNReal.ofReal ((1 / ((L - m + 1 : ℕ) : ℝ)) * X) + ENNReal.ofReal ((L : ℝ) * H r) :=
        ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal ((L : ℝ) / ((L - m + 1 : ℕ) : ℝ)) *
          ∑ u ∈ Finset.range (n + L), ta_a m S π u + ENNReal.ofReal ((L : ℝ) * H r) := by
        gcongr
        rw [ENNReal.ofReal_mul (by positivity)]
        calc ENNReal.ofReal (1 / ((L - m + 1 : ℕ) : ℝ)) * ENNReal.ofReal X
            ≤ ENNReal.ofReal (1 / ((L - m + 1 : ℕ) : ℝ)) *
                ((L : ℝ≥0∞) * ∑ u ∈ Finset.range (n + L), ta_a m S π u) := by gcongr
          _ = ENNReal.ofReal ((L : ℝ) / ((L - m + 1 : ℕ) : ℝ)) *
                ∑ u ∈ Finset.range (n + L), ta_a m S π u := by
              rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
              congr 2
              ring
