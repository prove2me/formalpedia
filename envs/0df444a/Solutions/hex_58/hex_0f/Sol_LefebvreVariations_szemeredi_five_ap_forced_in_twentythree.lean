-- Prove2me | solution 1 for LefebvreVariations.szemeredi_five_ap_forced_in_twentythree
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T16:14:43.488659+00:00
-- url     : https://prove2.me/submissions/5d8afb6a-7d3c-4c47-bcf3-e720c0c288ea

import Mathlib

namespace APSearch

/-- Bits `i - t*d` of `m` are set for every `t = 1..k`. -/
def hasAP (m i d : Nat) : Nat → Bool
  | 0 => true
  | k + 1 => m.testBit (i - (k + 1) * d) && hasAP m i d k

/-- No `d = 1..k` with `(L-1)*d ≤ i` closes an `L`-term AP ending at `i` inside `m`. -/
def okAux (L m i : Nat) : Nat → Bool
  | 0 => true
  | d + 1 => !(decide ((L - 1) * (d + 1) ≤ i) && hasAP m i (d + 1) (L - 1)) && okAux L m i d

/-- Is there an `L`-AP-free set of size `≥ K` extending mask `m` (elements below `i`, `c` of them)
using the next `n` elements? Prunes with: `n` consecutive elements hold at most `n - n / L`. -/
def go (K L : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, c => decide (K ≤ c)
  | n + 1, i, m, c => decide (K ≤ c + ((n + 1) - (n + 1) / L)) &&
      ((okAux L m i (i / (L - 1)) && go K L n (i + 1) (m ||| 2 ^ i) (c + 1)) || go K L n (i + 1) m c)

def mk (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => if f i then mk f i ||| 2 ^ i else mk f i

def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i + 1 => cnt f i + if f i then 1 else 0

theorem testBit_mk (f : Nat → Bool) (i j : Nat) :
    (mk f i).testBit j = (decide (j < i) && f j) := by
  induction i with
  | zero => simp [mk]
  | succ i ih =>
    by_cases hf : f i <;> by_cases hj : j = i
    · subst hj; simp [mk, hf]
    · simp only [mk, hf, if_true, Nat.testBit_lor, Nat.testBit_two_pow, ih]
      by_cases h : j < i <;> simp [h, Ne.symm hj] <;> omega
    · subst hj; simp [mk, hf, ih]
    · rw [mk, if_neg hf, ih]
      by_cases h : j < i <;> simp [h] <;> omega

theorem hasAP_bits (m i d : Nat) : ∀ k, hasAP m i d k = true →
    ∀ t, 1 ≤ t → t ≤ k → m.testBit (i - t * d) = true := by
  intro k
  induction k with
  | zero => intro _ t h1 h2; omega
  | succ k ih =>
    intro h t h1 h2
    simp only [hasAP, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge t (k + 1) with ht | ht
    · exact ih h.2 t h1 (by omega)
    · obtain rfl : t = k + 1 := by omega
      exact h.1

theorem okAux_true (L m i : Nat) : ∀ k,
    (∀ d, 1 ≤ d → d ≤ k → (L - 1) * d ≤ i → hasAP m i d (L - 1) = false) →
    okAux L m i k = true := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    simp only [okAux, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not, not_le]
    refine ⟨?_, ih fun d h1 h2 h3 => h d h1 (by omega) h3⟩
    by_cases hd : (L - 1) * (k + 1) ≤ i
    · exact Or.inr (h (k + 1) (by omega) le_rfl hd)
    · exact Or.inl (by omega)

theorem cnt_le (f : Nat → Bool) (i : Nat) : ∀ n, cnt f (i + n) ≤ cnt f i + n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, cnt]
    split <;> omega

theorem cnt_full (f : Nat → Bool) (j : Nat) : ∀ k, cnt f (j + k) = cnt f j + k →
    ∀ t, t < k → f (j + t) = true := by
  intro k
  induction k with
  | zero => intro _ t ht; omega
  | succ k ih =>
    intro h t ht
    have hle := cnt_le f j k
    rw [← Nat.add_assoc, cnt] at h
    by_cases hf : f (j + k) = true
    · rw [if_pos hf] at h
      rcases Nat.lt_or_ge t k with htk | htk
      · exact ih (by omega) t htk
      · obtain rfl : t = k := by omega
        exact hf
    · rw [if_neg hf] at h; omega

theorem cnt_window (N L : Nat) (f : Nat → Bool)
    (hfree : ∀ i d, 1 ≤ d → (L - 1) * d ≤ i → i < N → (∀ t, t ≤ L - 1 → f (i - t * d) = true) →
      False) :
    ∀ n i, i + n ≤ N → cnt f (i + n) ≤ cnt f i + (n - n / L) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos L with h0 | hL
    · rw [h0, Nat.div_zero, Nat.sub_zero]; exact cnt_le f i n
    rcases Nat.lt_or_ge n L with hn | hn
    · rw [Nat.div_eq_of_lt hn, Nat.sub_zero]; exact cnt_le f i n
    · have hw : cnt f (i + L) ≤ cnt f i + (L - 1) := by
        have := cnt_le f i L
        by_contra hgt
        have hall := cnt_full f i L (by omega)
        refine hfree (i + (L - 1)) 1 le_rfl (by omega) (by omega) fun t ht => ?_
        have := hall (L - 1 - t) (by omega)
        rwa [show i + (L - 1) - t * 1 = i + (L - 1 - t) by omega]
      have hrest := ih (n - L) (by omega) (i + L) (by omega)
      rw [show i + L + (n - L) = i + n by omega] at hrest
      have hdiv : n / L = (n - L) / L + 1 := by
        rw [Nat.div_eq_sub_div hL hn]
      have : (n - L) / L ≤ n - L := Nat.div_le_self _ _
      omega

/-- Completeness: an `L`-AP-free `f` on `[0,N)` with `K` elements makes `go` return `true`. -/
theorem go_complete (N K L : Nat) (f : Nat → Bool)
    (hfree : ∀ i d, 1 ≤ d → (L - 1) * d ≤ i → i < N → (∀ t, t ≤ L - 1 → f (i - t * d) = true) →
      False)
    (hK : K ≤ cnt f N) : go K L N 0 0 0 = true := by
  have key : ∀ n i, i + n = N → go K L n i (mk f i) (cnt f i) = true := by
    intro n
    induction n with
    | zero => intro i hi; subst hi; simpa [go] using hK
    | succ n ih =>
      intro i hi
      have hle := cnt_window N L f hfree (n + 1) i (by omega)
      rw [hi] at hle
      simp only [go, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      have hnext := ih (i + 1) (by omega)
      by_cases hf : f i = true
      · left
        refine ⟨okAux_true L _ i (i / (L - 1)) fun d h1 _ h3 => ?_, ?_⟩
        · by_contra hne
          simp only [Bool.not_eq_false] at hne
          refine hfree i d h1 h3 (by omega) fun t ht => ?_
          rcases Nat.eq_zero_or_pos t with rfl | htpos
          · simpa using hf
          · have hb := hasAP_bits _ i d _ hne t htpos ht
            rw [testBit_mk, Bool.and_eq_true] at hb
            exact hb.2
        · simpa [mk, cnt, hf] using hnext
      · right
        simpa [mk, cnt, hf] using hnext
  simpa [mk, cnt] using key N 0 (by omega)

end APSearch

open APSearch

theorem go_17_5_23 : go 17 5 23 0 0 0 = false := by decide +kernel

theorem solution (A : Finset (Fin 23)) (hA : 17 ≤ A.card) :
    ∃ (a d : ℕ) (_ : 1 ≤ d) (_ : a + 4 * d < 23),
      ∀ j : Fin 5,
        ∃ hlt : a + j.val * d < 23, ⟨a + j.val * d, hlt⟩ ∈ A := by
  classical
  by_contra hno
  let f : Nat → Bool := fun j => decide (∃ h : j < 23, (⟨j, h⟩ : Fin 23) ∈ A)
  have hcnt : ∀ n, cnt f n = ∑ j ∈ Finset.range n, if f j then 1 else 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [cnt, ih, Finset.sum_range_succ]
  have hK : 17 ≤ cnt f 23 := by
    rw [hcnt, ← Fin.sum_univ_eq_sum_range (fun j => if f j then 1 else 0) 23]
    have : (∑ x : Fin 23, if f x.val then 1 else 0) = A.card := by
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext x; simp [f]
    omega
  have hfree : ∀ i d, 1 ≤ d → (5 - 1) * d ≤ i → i < 23 →
      (∀ t, t ≤ 5 - 1 → f (i - t * d) = true) → False := by
    intro i d h1 h3 hi hall
    apply hno
    refine ⟨i - 4 * d, d, h1, by omega, fun j => ?_⟩
    have hj := hall (4 - j.val) (by omega)
    simp only [f, decide_eq_true_eq] at hj
    obtain ⟨h, hmem⟩ := hj
    have he : i - (4 - j.val) * d = i - 4 * d + j.val * d := by
      have := j.isLt
      interval_cases (j.val) <;> omega
    refine ⟨by omega, ?_⟩
    rw [show (⟨i - 4 * d + j.val * d, by omega⟩ : Fin 23) = ⟨i - (4 - j.val) * d, h⟩ from
      Fin.ext he.symm]
    exact hmem
  have := go_complete 23 17 5 f hfree hK
  rw [go_17_5_23] at this
  exact Bool.false_ne_true this
