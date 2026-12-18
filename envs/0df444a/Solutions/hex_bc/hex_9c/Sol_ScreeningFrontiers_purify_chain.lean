-- Prove2me | solution 1 for ScreeningFrontiers.purify_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T01:58:47.474818+00:00
-- url     : https://prove2.me/submissions/f2d19516-0e9b-4daa-8927-693d6368320a

import Mathlib
open MeasureTheory Set

namespace PurifyAux

variable {X : Type*}

/-- Sums of ψ-monotone chains on `[k,n)` lying in `Y` with all ψ-values at least `c`. -/
def chainSums (Y : Set X) (ψ : X → ℝ) (g : ℕ → X → ℝ) (n k : ℕ) (c : ℝ) : Set ℝ :=
  {s | ∃ y : ℕ → X, (∀ i, k ≤ i → i < n → y i ∈ Y ∧ c ≤ ψ (y i)) ∧
      (∀ i j, k ≤ i → i ≤ j → j < n → ψ (y i) ≤ ψ (y j)) ∧
      s = ∑ i ∈ Finset.Ico k n, g i (y i)}

/-- The value function (floored at `-B`). -/
noncomputable def valF (Y : Set X) (ψ : X → ℝ) (g : ℕ → X → ℝ) (n : ℕ) (B : ℝ) (k : ℕ)
    (c : ℝ) : ℝ :=
  sSup (insert (-B) (chainSums Y ψ g n k c))

lemma sum_abs_le (g : ℕ → X → ℝ) (n k : ℕ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ i < n, ∀ x, |g i x| ≤ C) (y : ℕ → X) :
    |∑ i ∈ Finset.Ico k n, g i (y i)| ≤ n * C := by
  calc |∑ i ∈ Finset.Ico k n, g i (y i)| ≤ ∑ i ∈ Finset.Ico k n, |g i (y i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Ico k n, C :=
        Finset.sum_le_sum (fun i hi => hC i (Finset.mem_Ico.1 hi).2 _)
    _ = ((n - k : ℕ) : ℝ) * C := by rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ ≤ n * C := mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n k) hC0

lemma bdd (Y : Set X) (ψ : X → ℝ) (g : ℕ → X → ℝ) (n : ℕ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ i < n, ∀ x, |g i x| ≤ C) (k : ℕ) (c : ℝ) :
    BddAbove (insert (-(n * C)) (chainSums Y ψ g n k c)) := by
  refine ⟨n * C, ?_⟩
  intro s hs
  rcases hs with rfl | ⟨y, _, _, rfl⟩
  · have : (0 : ℝ) ≤ n * C := mul_nonneg (Nat.cast_nonneg n) hC0
    linarith
  · exact (abs_le.1 (sum_abs_le g n k C hC0 hC y)).2

lemma valF_le (Y : Set X) (ψ : X → ℝ) (g : ℕ → X → ℝ) (n : ℕ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ i < n, ∀ x, |g i x| ≤ C) (k : ℕ) (c : ℝ) :
    |valF Y ψ g n (n * C) k c| ≤ n * C := by
  rw [abs_le]
  constructor
  · exact le_csSup (bdd Y ψ g n C hC0 hC k c) (mem_insert _ _)
  · apply csSup_le (insert_nonempty _ _)
    intro s hs
    rcases hs with rfl | ⟨y, _, _, rfl⟩
    · have : (0 : ℝ) ≤ n * C := mul_nonneg (Nat.cast_nonneg n) hC0
      linarith
    · exact (abs_le.1 (sum_abs_le g n k C hC0 hC y)).2

lemma valF_anti (Y : Set X) (ψ : X → ℝ) (g : ℕ → X → ℝ) (n : ℕ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ i < n, ∀ x, |g i x| ≤ C) (k : ℕ) :
    Antitone (valF Y ψ g n (n * C) k) := by
  intro c c' hcc
  apply csSup_le_csSup (bdd Y ψ g n C hC0 hC k c) (insert_nonempty _ _)
  apply insert_subset_insert
  rintro s ⟨y, hy1, hy2, rfl⟩
  exact ⟨y, fun i h1 h2 => ⟨(hy1 i h1 h2).1, le_trans hcc (hy1 i h1 h2).2⟩, hy2, rfl⟩

lemma const_le (Y : Set X) (ψ : X → ℝ) (g : ℕ → X → ℝ) (n : ℕ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ i < n, ∀ x, |g i x| ≤ C) (k : ℕ) (x : X) (hx : x ∈ Y) :
    ∑ i ∈ Finset.Ico k n, g i x ≤ valF Y ψ g n (n * C) k (ψ x) := by
  apply le_csSup (bdd Y ψ g n C hC0 hC k (ψ x))
  apply mem_insert_of_mem
  exact ⟨fun _ => x, fun i _ _ => ⟨hx, le_rfl⟩, fun i j _ _ _ => le_rfl, rfl⟩

lemma key (Y : Set X) (ψ : X → ℝ) (g : ℕ → X → ℝ) (n : ℕ) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ i < n, ∀ x, |g i x| ≤ C) (k : ℕ) (hk : k < n) (x : X) (hx : x ∈ Y) :
    g k x + valF Y ψ g n (n * C) (k + 1) (ψ x) ≤ valF Y ψ g n (n * C) k (ψ x) := by
  have hle : valF Y ψ g n (n * C) (k + 1) (ψ x) ≤ valF Y ψ g n (n * C) k (ψ x) - g k x := by
    apply csSup_le (insert_nonempty _ _)
    intro s hs
    rcases hs with rfl | ⟨y, hy1, hy2, rfl⟩
    · have h1 := const_le Y ψ g n C hC0 hC k x hx
      have h2 := sum_abs_le g n (k + 1) C hC0 hC (fun _ => x)
      rw [Finset.sum_eq_sum_Ico_succ_bot hk] at h1
      have := (abs_le.1 h2).1
      linarith
    · obtain ⟨y', hyk, hyi⟩ : ∃ y' : ℕ → X, y' k = x ∧ ∀ i, i ≠ k → y' i = y i :=
        ⟨fun i => if i = k then x else y i, by simp, fun i hi => by simp [hi]⟩
      have hP1 : ∀ i, k ≤ i → i < n → y' i ∈ Y ∧ ψ x ≤ ψ (y' i) := by
        intro i h1 h2
        by_cases hik : i = k
        · subst hik; rw [hyk]; exact ⟨hx, le_rfl⟩
        · rw [hyi i hik]; exact hy1 i (by omega) h2
      have hP2 : ∀ i j, k ≤ i → i ≤ j → j < n → ψ (y' i) ≤ ψ (y' j) := by
        intro i j h1 h2 h3
        by_cases hik : i = k
        · subst hik; rw [hyk]; exact (hP1 j (by omega) h3).2
        · rw [hyi i hik, hyi j (by omega)]; exact hy2 i j (by omega) h2 h3
      have hmem : ∑ i ∈ Finset.Ico k n, g i (y' i) ∈ chainSums Y ψ g n k (ψ x) :=
        ⟨y', hP1, hP2, rfl⟩
      have h1 := le_csSup (bdd Y ψ g n C hC0 hC k (ψ x)) (mem_insert_of_mem _ hmem)
      rw [Finset.sum_eq_sum_Ico_succ_bot hk, hyk] at h1
      have h3 : ∑ i ∈ Finset.Ico (k + 1) n, g i (y' i) = ∑ i ∈ Finset.Ico (k + 1) n, g i (y i) :=
        Finset.sum_congr rfl (fun i hi => by
          have := (Finset.mem_Ico.1 hi).1
          rw [hyi i (by omega)])
      rw [h3] at h1
      unfold valF
      linarith
  linarith

end PurifyAux

open PurifyAux in
theorem solution {X : Type*} [MeasurableSpace X] (Y : Set X) (hYne : Y.Nonempty)
    (ψ : X → ℝ) (hψ : Measurable ψ)
    (n : ℕ) (b : ℕ → Measure X) (hb : ∀ i < n, IsProbabilityMeasure (b i) ∧ b i Yᶜ = 0)
    (hst : ∀ i, i + 1 < n → ∀ h : X → ℝ, Measurable h → (∃ C, ∀ x, |h x| ≤ C) →
      (∀ x ∈ Y, ∀ y ∈ Y, ψ x ≤ ψ y → h x ≤ h y) → ∫ x, h x ∂(b i) ≤ ∫ x, h x ∂(b (i + 1)))
    (g : ℕ → X → ℝ) (hg : ∀ i < n, Measurable (g i)) (hgB : ∃ C, ∀ i < n, ∀ x, |g i x| ≤ C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ y : ℕ → X, (∀ i < n, y i ∈ Y) ∧ (∀ i j, i ≤ j → j < n → ψ (y i) ≤ ψ (y j)) ∧
      ∑ i ∈ Finset.range n, ∫ x, g i x ∂(b i) ≤ ∑ i ∈ Finset.range n, g i (y i) + ε := by
  obtain ⟨C0, hC0'⟩ := hgB
  set C := max C0 0 with hCdef
  have hC0 : 0 ≤ C := le_max_right _ _
  have hC : ∀ i < n, ∀ x, |g i x| ≤ C := fun i hi x => le_trans (hC0' i hi x) (le_max_left _ _)
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact ⟨fun _ => hYne.some, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i j _ hj => absurd hj (Nat.not_lt_zero _), by simp; linarith⟩
  set F := valF Y ψ g n (n * C) with hFdef
  have hFmeas : ∀ k, Measurable (fun x => F k (ψ x)) := fun k =>
    ((valF_anti Y ψ g n C hC0 hC k).measurable).comp hψ
  have hFbd : ∀ k x, |F k (ψ x)| ≤ n * C := fun k x => valF_le Y ψ g n C hC0 hC k (ψ x)
  have hFint : ∀ k i, i < n → Integrable (fun x => F k (ψ x)) (b i) := by
    intro k i hi
    have := (hb i hi).1
    exact Integrable.of_bound (hFmeas k).aestronglyMeasurable (n * C)
      (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs] using hFbd k x))
  have hgint : ∀ i, i < n → Integrable (g i) (b i) := by
    intro i hi
    have := (hb i hi).1
    exact Integrable.of_bound (hg i hi).aestronglyMeasurable C
      (ae_of_all _ (fun x => by simpa [Real.norm_eq_abs] using hC i hi x))
  have hae : ∀ i, i < n → ∀ᵐ x ∂(b i), x ∈ Y := by
    intro i hi
    rw [ae_iff]
    exact (hb i hi).2
  have claim : ∀ d k, k + d + 1 = n →
      ∑ i ∈ Finset.Ico k n, ∫ x, g i x ∂(b i) ≤ ∫ x, F k (ψ x) ∂(b k) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hkn : k < n := by omega
      rw [show n = k + 1 by omega, Nat.Ico_succ_singleton, Finset.sum_singleton]
      apply integral_mono_ae (hgint k hkn) (hFint k k hkn)
      filter_upwards [hae k hkn] with x hx
      have h1 := const_le Y ψ g n C hC0 hC k x hx
      rw [show n = k + 1 by omega, Nat.Ico_succ_singleton, Finset.sum_singleton] at h1
      rw [show n = k + 1 by omega] at hFdef
      simpa [hFdef] using h1
    | succ d ih =>
      intro k hk
      have hkn : k < n := by omega
      have hk1 : k + 1 < n := by omega
      have h1 := ih (k + 1) (by omega)
      have h2 := hst k hk1 (fun x => -F (k + 1) (ψ x)) (hFmeas (k + 1)).neg
        ⟨n * C, fun x => by rw [abs_neg]; exact hFbd (k + 1) x⟩
        (fun x _ y _ hxy => neg_le_neg (valF_anti Y ψ g n C hC0 hC (k + 1) hxy))
      rw [integral_neg, integral_neg] at h2
      have h3 : ∫ x, g k x ∂(b k) + ∫ x, F (k + 1) (ψ x) ∂(b k) ≤ ∫ x, F k (ψ x) ∂(b k) := by
        rw [← integral_add (hgint k hkn) (hFint (k + 1) k hkn)]
        apply integral_mono_ae ((hgint k hkn).add (hFint (k + 1) k hkn)) (hFint k k hkn)
        filter_upwards [hae k hkn] with x hx
        exact key Y ψ g n C hC0 hC k hkn x hx
      rw [Finset.sum_eq_sum_Ico_succ_bot hkn]
      linarith
  have h0 := claim (n - 1) 0 (by omega)
  rw [← Finset.range_eq_Ico] at h0
  have := (hb 0 hn).1
  obtain ⟨x, hxY, hxle⟩ := exists_notMem_null_integral_le (hFint 0 0 hn) (hb 0 hn).2
  have hx : x ∈ Y := by simpa using hxY
  obtain ⟨s, hs, hslt⟩ := exists_lt_of_lt_csSup (insert_nonempty (-(n * C : ℝ))
    (chainSums Y ψ g n 0 (ψ x))) (show F 0 (ψ x) - ε < F 0 (ψ x) by linarith)
  rcases hs with rfl | ⟨y, hy1, hy2, rfl⟩
  · refine ⟨fun _ => x, fun i _ => hx, fun i j _ _ => le_rfl, ?_⟩
    have := (abs_le.1 (sum_abs_le g n 0 C hC0 hC (fun _ => x))).1
    rw [← Finset.range_eq_Ico] at this
    linarith
  · refine ⟨y, fun i hi => (hy1 i (Nat.zero_le i) hi).1,
      fun i j hij hj => hy2 i j (Nat.zero_le i) hij hj, ?_⟩
    rw [← Finset.range_eq_Ico] at hslt
    linarith
