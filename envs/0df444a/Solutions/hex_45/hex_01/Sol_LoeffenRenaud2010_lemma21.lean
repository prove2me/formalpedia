-- Prove2me | solution 1 for LoeffenRenaud2010.lemma21
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-02T03:00:23.430939+00:00
-- url     : https://prove2.me/submissions/d2ef2d60-0848-476b-9e02-bf00abea46db

import Mathlib
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem kz_ratio (g : ℕ → ℝ) (s t : ℕ)
    (hpos : ∀ j, s ≤ j → j ≤ t + 1 → 0 < g j)
    (hlc : ∀ j, s ≤ j → j + 1 ≤ t → g (j+1) ^ 2 ≤ g j * g (j+2)) :
    ∀ a b, s ≤ a → a ≤ b → b ≤ t → g (a+1) * g b ≤ g (b+1) * g a := by
  intro a b ha hab hbt
  have key : ∀ d, a + d ≤ t → g (a+1) / g a ≤ g (a+d+1) / g (a+d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := hlc (a+d) (by omega) (by omega)
      have p0 := hpos (a+d) (by omega) (by omega)
      have p1 := hpos (a+d+1) (by omega) (by omega)
      have h3 : g (a+d+1) / g (a+d) ≤ g (a+(d+1)+1) / g (a+(d+1)) := by
        rw [div_le_div_iff₀ p0 (by rw [show a+(d+1) = a+d+1 by omega]; exact p1)]
        rw [show a+(d+1)+1 = a+d+2 by omega, show a+(d+1) = a+d+1 by omega]
        nlinarith
      exact h1.trans h3
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  have := key d hbt
  have pa := hpos a ha (by omega)
  have pb := hpos (a+d) (by omega) (by omega)
  rw [div_le_div_iff₀ pa pb] at this
  linarith

theorem LoeffenRenaud2010.lemma21
    (f u : ℕ → ℝ) (h0 : f 0 = 0)
    (hf : LoeffenRenaud2010.LogConvexSeq f 1)
    (hu0 : u 0 = 1)
    (hu : ∀ n : ℕ, 0 < n →
      u n = ∑ k ∈ Finset.Icc 1 n, u (n-k) * f k) :
    LoeffenRenaud2010.LogConvexSeq u 0 := by
  have hr : ∀ n, u (n+1) = ∑ k ∈ Finset.range (n+1), f (k+1) * u (n-k) := by
    intro n
    rw [hu (n+1) (by omega)]
    symm
    apply Finset.sum_nbij' (fun k => k + 1) (fun k => k - 1)
    · intro k hk; simp at hk ⊢; omega
    · intro k hk; simp at hk ⊢; omega
    · intro k hk; simp
    · intro k hk; simp at hk ⊢; omega
    · intro k hk; rw [mul_comm]; congr 2; omega
  have fnn : ∀ j, 0 ≤ f j := by
    intro j; rcases Nat.eq_zero_or_pos j with h | h
    · subst h; rw [h0]
    · exact (hf j h).1
  have unn : ∀ n, 0 ≤ u n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rw [hu0]; norm_num
      · rw [hr n]
        apply Finset.sum_nonneg
        intro k hk
        exact mul_nonneg (fnn _) (ih _ (by omega))
  have hr' : ∀ n, u (n+1) = f 1 * u n + ∑ k ∈ Finset.range n, f (k+2) * u (n-1-k) := by
    intro n
    rw [hr n, Finset.sum_range_succ']
    rw [add_comm]; congr 1
    apply Finset.sum_congr rfl; intro k hk; simp at hk; congr 2; omega
  refine fun n _ => ⟨unn n, ?_⟩
  by_cases hB : ∀ j, 2 ≤ j → f j = 0
  · -- degenerate case: u n = f 1 ^ n
    have hp : ∀ n, u n = f 1 ^ n := by
      intro n
      induction n with
      | zero => rw [hu0]; simp
      | succ n ih =>
        rw [hr' n, Finset.sum_eq_zero, ih]; · ring
        intro k _; rw [hB (k+2) (by omega)]; ring
    rw [hp, hp, hp]; apply le_of_eq; ring
  · -- all f j > 0 for j ≥ 1
    have up : ∀ i, 1 ≤ i → f i = 0 → ∀ d, f (i+d) = 0 := by
      intro i hi h d
      induction d with
      | zero => simpa using h
      | succ d ih =>
        have := hf (i+d) (by omega)
        rw [ih, zero_mul] at this
        have : f (i+d+1) ^ 2 = 0 := le_antisymm this.2 (sq_nonneg _)
        simpa [← add_assoc] using pow_eq_zero_iff (n:=2) (by norm_num) |>.mp this
    have down : ∀ d, f (2+d) = 0 → f 2 = 0 := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        intro h
        apply ih
        have := hf (1+d) (by omega)
        rw [show 1+d+2 = 2+(d+1) by omega, h, mul_zero, show 1+d+1 = 2+d by omega] at this
        exact pow_eq_zero_iff (n:=2) (by norm_num) |>.mp (le_antisymm this.2 (sq_nonneg _))
    have fpos : ∀ j, 1 ≤ j → 0 < f j := by
      intro j hj
      rcases (fnn j).lt_or_eq with h | h
      · exact h
      · exfalso; apply hB; intro i hi
        rcases Nat.lt_or_ge j 2 with hj2 | hj2
        · have := up j hj h.symm (i - j); rwa [show j + (i-j) = i by omega] at this
        · have h2 := down (j-2) (by rw [show 2+(j-2) = j by omega]; exact h.symm)
          have := up 2 (by norm_num) h2 (i-2); rwa [show 2 + (i-2) = i by omega] at this
    have upos : ∀ n, 0 < u n := by
      intro n
      induction n with
      | zero => rw [hu0]; norm_num
      | succ n ih =>
        rw [hr' n]
        have : 0 ≤ ∑ k ∈ Finset.range n, f (k+2) * u (n-1-k) :=
          Finset.sum_nonneg (fun k _ => mul_nonneg (fnn _) (unn _))
        have := mul_pos (fpos 1 le_rfl) ih
        linarith
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | m
      · have h1 : u 1 = f 1 := by
          have := hr' 0
          simp only [Finset.sum_range_zero, add_zero, zero_add] at this
          rw [this, hu0]; ring
        have e := hr' 1
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at e
        norm_num at e
        show u 1 ^ 2 ≤ u 0 * u 2
        rw [e, h1, hu0]; nlinarith [fnn 2]
      · have uR := kz_ratio u 0 (m+1) (fun j _ _ => upos j)
          (fun j _ hj => ih j (by omega) (by omega))
        have fR := kz_ratio f 1 (m+2) (fun j hj _ => fpos j hj)
          (fun j hj _ => (hf j hj).2)
        obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ j, c j = f (m+2) * f (j+1) - f (m+2+1) * f j :=
          ⟨_, fun j => rfl⟩
        have E1 : f (m+2) * u (m+2+1) - f (m+2+1) * u (m+2)
            = f (m+2) * f 1 * u (m+2) + ∑ k ∈ Finset.range (m+2), c (k+1) * u (m+1-k) := by
          have A1 := hr' (m+2)
          have A2 := hr (m+1)
          rw [show m+1+1 = m+2 from rfl] at A2
          have h3 : ∀ k, m+2-1-k = m+1-k := fun k => by omega
          simp only [h3] at A1
          have ex : ∑ k ∈ Finset.range (m+2), c (k+1) * u (m+1-k)
              = f (m+2) * ∑ k ∈ Finset.range (m+2), f (k+2) * u (m+1-k)
                - f (m+2+1) * ∑ k ∈ Finset.range (m+2), f (k+1) * u (m+1-k) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro k _; rw [hc]; ring
          rw [ex]
          linear_combination f (m+2) * A1 - f (m+2+1) * A2
        have E2 : f (m+2) * u (m+2) - f (m+2+1) * u (m+1)
            = f (m+2) * f 1 * u (m+1) + ∑ k ∈ Finset.range (m+1), c (k+1) * u (m-k) := by
          have B1 := hr' (m+1)
          have B2 := hr m
          rw [show m+1+1 = m+2 from rfl] at B1
          have h3 : ∀ k, m+1-1-k = m-k := fun k => by omega
          simp only [h3] at B1
          have ex : ∑ k ∈ Finset.range (m+1), c (k+1) * u (m-k)
              = f (m+2) * ∑ k ∈ Finset.range (m+1), f (k+2) * u (m-k)
                - f (m+2+1) * ∑ k ∈ Finset.range (m+1), f (k+1) * u (m-k) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro k _; rw [hc]; ring
          rw [ex]
          linear_combination f (m+2) * B1 - f (m+2+1) * B2
        have S1 : ∑ k ∈ Finset.range (m+2), c (k+1) * u (m+1-k)
            = ∑ k ∈ Finset.range (m+1), c (k+1) * u (m+1-k) := by
          rw [Finset.sum_range_succ, hc (m+1+1)]
          rw [show m+1+1 = m+2 from rfl]; ring
        have S3 : ∑ k ∈ Finset.range (m+1), c (k+1) * (u (m+1) * u (m+1-k) - u (m+2) * u (m-k))
            = u (m+1) * ∑ k ∈ Finset.range (m+1), c (k+1) * u (m+1-k)
              - u (m+2) * ∑ k ∈ Finset.range (m+1), c (k+1) * u (m-k) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl; intro k _; ring
        have hnn : 0 ≤ ∑ k ∈ Finset.range (m+1), c (k+1) * (u (m+1) * u (m+1-k) - u (m+2) * u (m-k)) := by
          apply Finset.sum_nonneg; intro k hk
          simp only [Finset.mem_range] at hk
          have h1 : c (k+1) ≤ 0 := by
            have := fR (k+1) (m+2) (by omega) (by omega) le_rfl
            rw [hc]; linarith
          have h2 : u (m+1) * u (m+1-k) - u (m+2) * u (m-k) ≤ 0 := by
            have := uR (m-k) (m+1) (by omega) (by omega) le_rfl
            rw [show m+1+1 = m+2 from rfl] at this
            rw [show m+1-k = m-k+1 by omega]; linarith
          exact mul_nonneg_of_nonpos_of_nonpos h1 h2
        have key : f (m+2) * (u (m+1) * u (m+2+1) - u (m+2) ^ 2)
            = ∑ k ∈ Finset.range (m+1), c (k+1) * (u (m+1) * u (m+1-k) - u (m+2) * u (m-k)) := by
          rw [S3, ← S1]
          linear_combination u (m+1) * E1 - u (m+2) * E2
        have fNp : 0 < f (m+2) := fpos (m+2) (by omega)
        have hA : 0 ≤ u (m+1) * u (m+2+1) - u (m+2) ^ 2 := by
          by_contra hneg; push_neg at hneg
          have := mul_neg_of_pos_of_neg fNp hneg
          linarith
        rw [show m+1+1 = m+2 from rfl, show m+1+2 = m+2+1 from rfl]
        linarith

theorem solution
    (f u : ℕ → ℝ) (h0 : f 0 = 0)
    (hf : LoeffenRenaud2010.LogConvexSeq f 1)
    (hu0 : u 0 = 1)
    (hu : ∀ n : ℕ, 0 < n →
      u n = ∑ k ∈ Finset.Icc 1 n, u (n-k) * f k) :
    LoeffenRenaud2010.LogConvexSeq u 0 :=
  LoeffenRenaud2010.lemma21 f u h0 hf hu0 hu
