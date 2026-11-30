-- Prove2me | solution 1 for FrozenGapNativeResidue.native_residue_injective
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T04:22:52.4147+00:00
-- url     : https://prove2.me/submissions/db5954f8-3125-4ad3-a104-de4b9dcd25f2

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# Native residue injectivity and the macro period of native block orbits

For the frozen-gap maps `F₁ x = (2187 x + 189) / 2048` and `F₂ x = (59049 x + 5103) / 65536`
(`false` = letter 1, `true` = letter 2, letters applied left to right), a word with `U` letters
`1` and `V` letters `2` acts as `x ↦ (A x + B) / D`, `A = 3^(7U+10V)`, `D = 2^(11U+16V)`.

Main result (`native_residue_injective`): distinct words with the same letter counts have
intercepts `B` that are incongruent modulo `D`.  Proof: at the first differing letter the
intercepts differ by `cD(prefix)` times `2048 · (odd)` (the intercept of a nonempty word is odd,
and `81 · 189 · 3^(p-7) = 81 · 5103 · 3^(p-10)`), while the remaining suffix still has `D` divisible
by `2^11 · 2048`.

Corollary (`native_macro_period`, from the pure `macro_period`, proved here in full): pairwise
distinct equal-count blocks, an integer orbit through them whose sites lie in a window of
width `< D`, and periodic labels: the next block is determined by the current one and the labels
have a period `≤` the number of blocks.  The window is a hypothesis (the r5 interval estimate).
-/


namespace FrozenGapMacroPeriod

theorem dvd_of_dvd_mul_coprime {A D z : ℤ} (hcop : IsCoprime A D) (hdiv : D ∣ A * z) :
    D ∣ z :=
  hcop.symm.dvd_of_dvd_mul_left hdiv

theorem eq_of_dvd_of_abs_lt {D z : ℤ} (hdiv : D ∣ z) (habs : |z| < D) : z = 0 :=
  Int.eq_zero_of_abs_lt_dvd hdiv habs

/-- Equal labels give equal entry sites. -/
theorem same_label_same_site {r : ℕ} (x : ℤ → ℤ) (t : ℤ → Fin r) (A D : ℤ) (b : Fin r → ℤ)
    (hcop : IsCoprime A D) (hwidth : ∀ i j : ℤ, |x i - x j| < D)
    (hstep : ∀ j : ℤ, D * x (j + 1) = A * x j + b (t j)) {i j : ℤ} (hij : t i = t j) :
    x i = x j := by
  have hdiff : D * (x (i + 1) - x (j + 1)) = A * (x i - x j) := by
    have h1 := hstep i
    have h2 := hstep j
    rw [hij] at h1
    linear_combination h1 - h2
  have hdivX : D ∣ x i - x j := dvd_of_dvd_mul_coprime hcop ⟨_, hdiff.symm⟩
  exact sub_eq_zero.mp (eq_of_dvd_of_abs_lt hdivX (hwidth i j))

/-- Equal entry sites give equal labels. -/
theorem same_site_same_label {r : ℕ} (x : ℤ → ℤ) (t : ℤ → Fin r) (A D : ℤ) (b : Fin r → ℤ)
    (hbmod : ∀ a c : Fin r, D ∣ b a - b c → a = c)
    (hstep : ∀ j : ℤ, D * x (j + 1) = A * x j + b (t j)) {i j : ℤ} (hij : x i = x j) :
    t i = t j := by
  apply hbmod
  refine ⟨x (i + 1) - x (j + 1), ?_⟩
  have h1 := hstep i
  have h2 := hstep j
  rw [hij] at h1
  linear_combination h2 - h1

/-- The next label is determined by the current one. -/
theorem next_label_determined {r : ℕ} (x : ℤ → ℤ) (t : ℤ → Fin r) (A D : ℤ) (b : Fin r → ℤ)
    (hD : 0 < D) (hcop : IsCoprime A D) (hwidth : ∀ i j : ℤ, |x i - x j| < D)
    (hstep : ∀ j : ℤ, D * x (j + 1) = A * x j + b (t j))
    (hbmod : ∀ a c : Fin r, D ∣ b a - b c → a = c) :
    ∀ i j : ℤ, t i = t j → t (i + 1) = t (j + 1) := by
  intro i j hij
  have hsite := same_label_same_site x t A D b hcop hwidth hstep hij
  have hmul : D * x (i + 1) = D * x (j + 1) := by
    rw [hstep i, hstep j, hsite, hij]
  exact same_site_same_label x t A D b hbmod hstep (mul_left_cancel₀ (ne_of_gt hD) hmul)

/-- A label sequence with a deterministic successor and some period has a period `≤ r`. -/
theorem period_le_card {r : ℕ} (t : ℤ → Fin r) (N : ℕ) (hN : 0 < N)
    (hper : ∀ m : ℤ, t (m + N) = t m)
    (hnext : ∀ i j : ℤ, t i = t j → t (i + 1) = t (j + 1)) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ r ∧ ∀ m : ℤ, t (m + q) = t m := by
  -- two of `t 0, …, t r` agree
  obtain ⟨a, c, hac, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (r + 1) => t (k.val : ℤ)) (by simp)
  have hac' : a.val ≠ c.val := fun h => hac (Fin.ext h)
  obtain ⟨i, j, hij, hteq, hj⟩ : ∃ i j : ℕ, i < j ∧ t (i : ℤ) = t (j : ℤ) ∧ j ≤ r := by
    rcases Nat.lt_or_gt_of_ne hac' with h | h
    · exact ⟨a.val, c.val, h, heq, Nat.lt_succ_iff.mp c.isLt⟩
    · exact ⟨c.val, a.val, h, heq.symm, Nat.lt_succ_iff.mp a.isLt⟩
  refine ⟨j - i, by omega, by omega, ?_⟩
  have htail : ∀ k : ℕ, t ((i : ℤ) + k) = t ((j : ℤ) + k) := by
    intro k
    induction k with
    | zero => simpa using hteq
    | succ k ih =>
      have := hnext _ _ ih
      push_cast
      rw [← add_assoc, ← add_assoc]
      exact this
  have hshift : ∀ (m : ℤ) (s : ℕ), t (m + (s : ℤ) * N) = t m := by
    intro m s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show m + ((s + 1 : ℕ) : ℤ) * N = (m + (s : ℤ) * N) + N by push_cast; ring, hper, ih]
  intro m
  obtain ⟨s, hs⟩ : ∃ s : ℕ, (i : ℤ) ≤ m + (s : ℤ) * N := by
    refine ⟨(i - m).toNat, ?_⟩
    have h1 : (i : ℤ) - m ≤ ((i - m).toNat : ℤ) := Int.self_le_toNat _
    have h2 : ((i - m).toNat : ℤ) ≤ ((i - m).toNat : ℤ) * N := by
      have : (1 : ℤ) ≤ N := by exact_mod_cast hN
      have h0 : (0 : ℤ) ≤ ((i - m).toNat : ℤ) := by positivity
      nlinarith
    linarith
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m + (s : ℤ) * N = (i : ℤ) + k :=
    ⟨(m + (s : ℤ) * N - i).toNat, by rw [Int.toNat_of_nonneg (by linarith)]; ring⟩
  have h1 := hshift (m + ((j - i : ℕ) : ℤ)) s
  have h2 := hshift m s
  rw [← h1, ← h2, show m + ((j - i : ℕ) : ℤ) + (s : ℤ) * N = (j : ℤ) + k by
    rw [Nat.cast_sub hij.le]; linarith, hk]
  exact (htail k).symm

/-- **Macro period.**  Coprime `A`, `D > 0`, intercepts pairwise incongruent modulo `D`, an
integer orbit `D x_{j+1} = A x_j + b(t_j)` inside a window of width `< D`: the next label is a
function of the current label, and an `N`-periodic label sequence has a period between `1`
and `r`. -/
theorem macro_period {r : ℕ} (x : ℤ → ℤ) (t : ℤ → Fin r) (A D : ℤ) (b : Fin r → ℤ)
    (hD : 0 < D) (hcop : IsCoprime A D) (hwidth : ∀ i j : ℤ, |x i - x j| < D)
    (hstep : ∀ j : ℤ, D * x (j + 1) = A * x j + b (t j))
    (hbmod : ∀ a c : Fin r, D ∣ b a - b c → a = c)
    (N : ℕ) (hN : 0 < N) (hper : ∀ m : ℤ, t (m + N) = t m) :
    (∀ i j : ℤ, t i = t j → t (i + 1) = t (j + 1)) ∧
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ r ∧ ∀ m : ℤ, t (m + q) = t m := by
  have hnext := next_label_determined x t A D b hD hcop hwidth hstep hbmod
  exact ⟨hnext, period_le_card t N hN hper hnext⟩

end FrozenGapMacroPeriod

namespace FrozenGapNativeResidue

open BalancedFrozenGap

/-! ## Integer data of the composite -/

/-- Slope numerator of a letter. -/
def slope (b : Bool) : ℤ := if b then 59049 else 2187

/-- Intercept numerator of a letter. -/
def icpt (b : Bool) : ℤ := if b then 5103 else 189

/-- Denominator of a letter. -/
def denom (b : Bool) : ℤ := if b then 65536 else 2048

/-- Slope numerator `A` of the composite of a word. -/
def cA : List Bool → ℤ
  | [] => 1
  | b :: w => cA w * slope b

/-- Denominator `D` of the composite of a word. -/
def cD : List Bool → ℤ
  | [] => 1
  | b :: w => cD w * denom b

/-- Intercept numerator `B` of the composite of a word. -/
def cB : List Bool → ℤ
  | [] => 0
  | b :: w => cA w * icpt b + cB w * denom b

/-- Exponent of `3` in `A`. -/
def pe : List Bool → ℕ
  | [] => 0
  | b :: w => pe w + if b then 10 else 7

/-- Exponent of `2` in `D`. -/
def ke : List Bool → ℕ
  | [] => 0
  | b :: w => ke w + if b then 16 else 11

theorem cA_eq (w : List Bool) : cA w = 3 ^ pe w := by
  induction w with
  | nil => simp [cA, pe]
  | cons b w ih => cases b <;> simp [cA, pe, ih, slope, pow_add]

theorem cD_eq (w : List Bool) : cD w = 2 ^ ke w := by
  induction w with
  | nil => simp [cD, ke]
  | cons b w ih => cases b <;> simp [cD, ke, ih, denom, pow_add]

theorem pe_eq_count (w : List Bool) : pe w = 7 * w.count false + 10 * w.count true := by
  induction w with
  | nil => simp [pe]
  | cons b w ih => cases b <;> simp [pe, ih] <;> omega

theorem ke_eq_count (w : List Bool) : ke w = 11 * w.count false + 16 * w.count true := by
  induction w with
  | nil => simp [ke]
  | cons b w ih => cases b <;> simp [ke, ih] <;> omega

theorem cD_pos (w : List Bool) : 0 < cD w := by
  rw [cD_eq]; positivity

/-- The composite map of a word is `x ↦ (A x + B) / D`. -/
theorem wordMap_eq (w : List Bool) (x : ℚ) :
    wordMap w x = ((cA w : ℚ) * x + cB w) / cD w := by
  induction w generalizing x with
  | nil => simp [wordMap, cA, cB, cD]
  | cons b w ih =>
    have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
    cases b <;>
    · simp only [wordMap, ih, letterMap, cA, cB, cD, slope, icpt, denom]
      push_cast
      field_simp
      ring


/-- `2^K F_w(0)` is the integer intercept `B_w` when `D_w = 2^K`. -/
theorem num_intercept (w : List Bool) (K : ℕ) (hk : ke w = K) :
    ((2 : ℚ) ^ K * wordMap w 0).num = cB w := by
  have hD : (cD w : ℚ) = 2 ^ K := by rw [cD_eq, hk]; push_cast; rfl
  have hD0 : ((2 : ℚ) ^ K) ≠ 0 := by positivity
  rw [wordMap_eq, hD, mul_zero, zero_add, mul_div_cancel₀ _ hD0]
  exact Rat.num_intCast _

theorem cA_cons_false (w : List Bool) : cA (false :: w) = cA w * 2187 := rfl
theorem cA_cons_true (w : List Bool) : cA (true :: w) = cA w * 59049 := rfl
theorem cD_cons_false (w : List Bool) : cD (false :: w) = cD w * 2048 := rfl
theorem cD_cons_true (w : List Bool) : cD (true :: w) = cD w * 65536 := rfl
theorem cB_cons_false (w : List Bool) : cB (false :: w) = cA w * 189 + cB w * 2048 := rfl
theorem cB_cons_true (w : List Bool) : cB (true :: w) = cA w * 5103 + cB w * 65536 := rfl

theorem cA_counts {x y : List Bool} (h1 : x.count false = y.count false)
    (h2 : x.count true = y.count true) : cA x = cA y := by
  rw [cA_eq, cA_eq, pe_eq_count, pe_eq_count, h1, h2]

theorem cD_counts {x y : List Bool} (h1 : x.count false = y.count false)
    (h2 : x.count true = y.count true) : cD x = cD y := by
  rw [cD_eq, cD_eq, ke_eq_count, ke_eq_count, h1, h2]

theorem eq_nil_of_counts (x : List Bool) (h1 : x.count false = 0) (h2 : x.count true = 0) :
    x = [] := by
  cases x with
  | nil => rfl
  | cons b x =>
    cases b
    · simp at h1
    · simp at h2

theorem cA_odd (w : List Bool) : cA w % 2 = 1 := by
  rw [cA_eq]
  obtain ⟨t, ht⟩ : Odd ((3 : ℤ) ^ pe w) := Odd.pow ⟨1, by norm_num⟩
  omega

theorem cB_odd (w : List Bool) (hw : w ≠ []) : cB w % 2 = 1 := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w =>
    have h := cA_odd w
    cases b
    · rw [cB_cons_false]; omega
    · rw [cB_cons_true]; omega

theorem ke_ge {w : List Bool} (hw : w ≠ []) : 11 ≤ ke w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => cases b <;> simp [ke]

/-! ## Residues of equal-count intercepts modulo `D` -/

theorem mixed_not_dvd (x y : List Bool) (h1 : x.count false + 1 = y.count false)
    (h2 : x.count true = y.count true + 1) :
    ¬ (4096 : ℤ) ∣ cB (false :: x) - cB (true :: y) := by
  have hA : cA (false :: x) = cA (true :: y) := cA_counts (by simp; omega) (by simp; omega)
  rw [cA_cons_false, cA_cons_true] at hA
  have hx : x ≠ [] := by
    rintro rfl
    simp at h2
  have ho := cB_odd x hx
  rw [cB_cons_false, cB_cons_true]
  omega

theorem dvd4096_cD (b : Bool) (x : List Bool) (hx : x ≠ []) : (4096 : ℤ) ∣ cD (b :: x) := by
  have h : (2048 : ℤ) ∣ cD x := by
    rw [cD_eq]
    have := pow_dvd_pow (2 : ℤ) (ke_ge hx)
    norm_num at this
    exact this
  obtain ⟨k, hk⟩ := h
  cases b
  · exact ⟨k * 1024, by rw [cD_cons_false, hk]; ring⟩
  · exact ⟨k * 32768, by rw [cD_cons_true, hk]; ring⟩

/-- Distinct words with the same letter counts have intercepts incongruent modulo `D`. -/
theorem residue_inj (x : List Bool) : ∀ y : List Bool, x.count false = y.count false →
    x.count true = y.count true → x ≠ y → ¬ cD x ∣ cB x - cB y := by
  induction x with
  | nil =>
    intro y h1 h2 hne
    exact absurd (eq_nil_of_counts y (by simpa using h1.symm) (by simpa using h2.symm)).symm hne
  | cons b x ih =>
    intro y h1 h2 hne
    cases y with
    | nil =>
      exact absurd (eq_nil_of_counts _ (by simpa using h1) (by simpa using h2)) (by simp)
    | cons b' y =>
      cases b <;> cases b'
      · simp at h1 h2
        have hA := cA_counts h1 h2
        have hne' : x ≠ y := fun h => hne (by rw [h])
        intro hd
        apply ih y h1 h2 hne'
        rw [cD_cons_false, cB_cons_false, cB_cons_false, hA,
          show cA y * 189 + cB x * 2048 - (cA y * 189 + cB y * 2048) = (cB x - cB y) * 2048 by
            ring] at hd
        exact (mul_dvd_mul_iff_right (by norm_num : (2048 : ℤ) ≠ 0)).mp hd
      · simp at h1 h2
        have hx : x ≠ [] := by
          rintro rfl
          simp at h2
        intro hd
        exact mixed_not_dvd x y (by omega) (by omega) ((dvd4096_cD false x hx).trans hd)
      · simp at h1 h2
        have hx : x ≠ [] := by
          rintro rfl
          simp at h1
        intro hd
        apply mixed_not_dvd y x (by omega) (by omega)
        have := (dvd4096_cD true x hx).trans hd
        rw [← neg_sub]
        exact this.neg_right
      · simp at h1 h2
        have hA := cA_counts h1 h2
        have hne' : x ≠ y := fun h => hne (by rw [h])
        intro hd
        apply ih y h1 h2 hne'
        rw [cD_cons_true, cB_cons_true, cB_cons_true, hA,
          show cA y * 5103 + cB x * 65536 - (cA y * 5103 + cB y * 65536) = (cB x - cB y) * 65536 by
            ring] at hd
        exact (mul_dvd_mul_iff_right (by norm_num : (65536 : ℤ) ≠ 0)).mp hd

/-- **Native residue injectivity.**  Distinct words `x ≠ y` with the same letter counts have
integer intercepts `B = 2^K F(0)` that are incongruent modulo `D = 2^K`. -/
theorem native_residue_injective (x y : List Bool) (h1 : x.count false = y.count false)
    (h2 : x.count true = y.count true) (hne : x ≠ y) :
    ¬ (2 : ℤ) ^ (11 * x.count false + 16 * x.count true) ∣
      ((2 : ℚ) ^ (11 * x.count false + 16 * x.count true) * wordMap x 0).num -
        ((2 : ℚ) ^ (11 * x.count false + 16 * x.count true) * wordMap y 0).num := by
  rw [num_intercept x _ (ke_eq_count x), num_intercept y _ (by rw [ke_eq_count, h1, h2]),
    ← ke_eq_count, ← cD_eq]
  exact residue_inj x y h1 h2 hne

/-- **Native macro period** (conditional on the window).  Pairwise distinct blocks
`bl : Fin r → List Bool` with common counts `(U, V)`, an integer orbit `x_{j+1} = F_{bl(t_j)}(x_j)`
whose sites lie in a window of width `< 2^(11U+16V)`, and `N`-periodic labels: the next block is a
function of the current one, and the labels have a period between `1` and `r`. -/
theorem native_macro_period (U V r : ℕ) (bl : Fin r → List Bool)
    (hcnt : ∀ a, (bl a).count false = U ∧ (bl a).count true = V)
    (hinj : Function.Injective bl) (x : ℤ → ℤ) (t : ℤ → Fin r)
    (hstep : ∀ j : ℤ, wordMap (bl (t j)) (x j : ℚ) = (x (j + 1) : ℚ))
    (hwidth : ∀ i j : ℤ, |x i - x j| < 2 ^ (11 * U + 16 * V))
    (N : ℕ) (hN : 0 < N) (hper : ∀ m : ℤ, t (m + N) = t m) :
    (∀ i j : ℤ, t i = t j → t (i + 1) = t (j + 1)) ∧
      ∃ q : ℕ, 1 ≤ q ∧ q ≤ r ∧ ∀ m : ℤ, t (m + q) = t m := by
  have hA : ∀ a, cA (bl a) = 3 ^ (7 * U + 10 * V) := fun a => by
    rw [cA_eq, pe_eq_count, (hcnt a).1, (hcnt a).2]
  have hD : ∀ a, cD (bl a) = 2 ^ (11 * U + 16 * V) := fun a => by
    rw [cD_eq, ke_eq_count, (hcnt a).1, (hcnt a).2]
  apply FrozenGapMacroPeriod.macro_period x t (3 ^ (7 * U + 10 * V)) (2 ^ (11 * U + 16 * V))
    (fun a => cB (bl a)) (by positivity)
    ((show IsCoprime (3 : ℤ) 2 from ⟨1, -1, by norm_num⟩).pow) hwidth _ _ N hN hper
  · intro j
    have h := hstep j
    rw [wordMap_eq, div_eq_iff (by exact_mod_cast (cD_pos _).ne')] at h
    have h' : cA (bl (t j)) * x j + cB (bl (t j)) = x (j + 1) * cD (bl (t j)) := by
      exact_mod_cast h
    rw [hA, hD] at h'
    linear_combination -h'
  · intro a c hd
    by_contra hac
    have hcnta := hcnt a
    have hcntc := hcnt c
    apply residue_inj (bl a) (bl c) (by rw [hcnta.1, hcntc.1]) (by rw [hcnta.2, hcntc.2])
      (fun h => hac (hinj h))
    rw [hD]
    exact hd

/-- Non-vacuity of the residue statement: `12` and `21` (`B = 21611205`, `23546565`, which differ by
`1935360 = 2^11 · 945`, not a multiple of `D = 2^27`). -/
example : [false, true].count false = [true, false].count false ∧
    [false, true].count true = [true, false].count true ∧ [false, true] ≠ [true, false] := by
  refine ⟨by simp, by simp, by simp⟩

end FrozenGapNativeResidue

open BalancedFrozenGap in
theorem solution (x y : List Bool) (h1 : x.count false = y.count false)
    (h2 : x.count true = y.count true) (hne : x ≠ y) :
    ¬ (2 : ℤ) ^ (11 * x.count false + 16 * x.count true) ∣
      ((2 : ℚ) ^ (11 * x.count false + 16 * x.count true) * wordMap x 0).num -
        ((2 : ℚ) ^ (11 * x.count false + 16 * x.count true) * wordMap y 0).num :=
  FrozenGapNativeResidue.native_residue_injective x y h1 h2 hne
