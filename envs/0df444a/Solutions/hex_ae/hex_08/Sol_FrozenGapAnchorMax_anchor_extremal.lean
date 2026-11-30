-- Prove2me | solution 1 for FrozenGapAnchorMax.anchor_extremal
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-29T05:10:12.079801+00:00
-- url     : https://prove2.me/submissions/eb197bb0-be91-4d61-804c-152bae96d449

import Mathlib
import Definitions.hex_c9.hex_13.Def_FrozenGapBalancedWords

/-!
# Explicit anchor bound for equal-clock block decompositions

For the frozen-gap maps `F₁ x = (2187 x + 189) / 2048` and `F₂ x = (59049 x + 5103) / 65536`
(`false` = letter 1, `true` = letter 2, letters applied left to right), let `W_0, …, W_{k-1}` be
blocks with common counts `(u, v)`, `A = 3^(7u+10v) < D = 2^(11u+16v)`, and `z` a rational fixed
point of their concatenation.  Main result (`anchor_extremal`): if some block-entry site is
`≥ q`, then `q (D - A) ≤ D F_{2^v 1^u}(0)`, the intercept of the extremal word `2^v 1^u`, whose
closed form is `(7/81) D (Σ_{j=1}^u a^j + a^u Σ_{j=1}^v b^j)`, `a = 2187/2048`, `b = 59049/65536`.

Proof.  The anchor bound (`FrozenGapAnchorCollatz.anchor_blocks`) gives `q (D - A) ≤ B_W` for a
block `W`, and the maximal-intercept theorem (`FrozenGapMaxIntercept.max_intercept`) gives
`B_W ≤ B_{2^v 1^u}`; both are proved here in full.
-/


namespace FrozenGapAnchor

/-- A periodic sequence is determined by its values below the period. -/
theorem per_mod (x : ℕ → ℚ) (N : ℕ) (hper : ∀ j, x (j + N) = x j) (j : ℕ) :
    x j = x (j % N) := by
  have h : ∀ t r, x (r + t * N) = x r := by
    intro t r
    induction t with
    | zero => simp
    | succ t ih => rw [show r + (t + 1) * N = r + t * N + N by ring, hper, ih]
  conv_lhs => rw [← Nat.mod_add_div j N]
  rw [mul_comm, h]

/-- The orbit has a maximal point, which is a successor of some orbit point. -/
theorem exists_max (x : ℕ → ℚ) (N : ℕ) (hN : 0 < N) (hper : ∀ j, x (j + N) = x j) :
    ∃ j₀, ∀ j, x j ≤ x j₀ := by
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image (Finset.range N) x
    ⟨0, Finset.mem_range.mpr hN⟩
  refine ⟨j₀, fun j => ?_⟩
  rw [per_mod x N hper j]
  exact hj₀ _ (Finset.mem_range.mpr (Nat.mod_lt _ hN))

/-- **Anchor lemma (strict).** If every fixed point is `< M`, every orbit point is `< M`. -/
theorem anchor_upper_strict (x a b d : ℕ → ℚ) (N : ℕ) (hN : 0 < N)
    (hper : ∀ j, x (j + N) = x j) (ha : ∀ i, 0 ≤ a i) (had : ∀ i, a i < d i)
    (hstep : ∀ i, d i * x (i + 1) = a i * x i + b i) (M : ℚ)
    (hM : ∀ i, b i < M * (d i - a i)) : ∀ j, x j < M := by
  obtain ⟨j₀, hj₀⟩ := exists_max x N hN hper
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = j₀ + N := ⟨j₀ + N - 1, by omega⟩
  have hx : x (i + 1) = x j₀ := by rw [hi, hper]
  have h1 := hstep i
  rw [hx] at h1
  have h2 : a i * x i ≤ a i * x j₀ := mul_le_mul_of_nonneg_left (hj₀ i) (ha i)
  have h3 : (d i - a i) * x j₀ < (d i - a i) * M := by nlinarith [hM i]
  have h4 : x j₀ < M := lt_of_mul_lt_mul_left h3 (sub_pos.mpr (had i)).le
  exact fun j => lt_of_le_of_lt (hj₀ j) h4

/-- **Anchor lemma.** If every fixed point is `≤ M`, every orbit point is `≤ M`. -/
theorem anchor_upper (x a b d : ℕ → ℚ) (N : ℕ) (hN : 0 < N)
    (hper : ∀ j, x (j + N) = x j) (ha : ∀ i, 0 ≤ a i) (had : ∀ i, a i < d i)
    (hstep : ∀ i, d i * x (i + 1) = a i * x i + b i) (M : ℚ)
    (hM : ∀ i, b i ≤ M * (d i - a i)) : ∀ j, x j ≤ M := by
  obtain ⟨j₀, hj₀⟩ := exists_max x N hN hper
  obtain ⟨i, hi⟩ : ∃ i, i + 1 = j₀ + N := ⟨j₀ + N - 1, by omega⟩
  have hx : x (i + 1) = x j₀ := by rw [hi, hper]
  have h1 := hstep i
  rw [hx] at h1
  have h2 : a i * x i ≤ a i * x j₀ := mul_le_mul_of_nonneg_left (hj₀ i) (ha i)
  have h3 : (d i - a i) * x j₀ ≤ (d i - a i) * M := by nlinarith [hM i]
  have h4 : x j₀ ≤ M := le_of_mul_le_mul_left h3 (sub_pos.mpr (had i))
  exact fun j => le_trans (hj₀ j) h4

/-- **Anchor lemma, lower side.** If every fixed point is `≥ m`, every orbit point is `≥ m`. -/
theorem anchor_lower (x a b d : ℕ → ℚ) (N : ℕ) (hN : 0 < N)
    (hper : ∀ j, x (j + N) = x j) (ha : ∀ i, 0 ≤ a i) (had : ∀ i, a i < d i)
    (hstep : ∀ i, d i * x (i + 1) = a i * x i + b i) (m : ℚ)
    (hm : ∀ i, m * (d i - a i) ≤ b i) : ∀ j, m ≤ x j := by
  have h := anchor_upper (fun j => -x j) a (fun i => -b i) d N hN (fun j => by simp [hper])
    ha had (fun i => by linear_combination -(hstep i)) (-m) (fun i => by linarith [hm i])
  intro j
  linarith [h j]

end FrozenGapAnchor

namespace FrozenGapAnchorCollatz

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

theorem wordMap_append (u v : List Bool) (x : ℚ) :
    wordMap (u ++ v) x = wordMap v (wordMap u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih => exact ih _

theorem wordMap_flatten_append (L : List (List Bool)) (W : List Bool) (x : ℚ) :
    wordMap (L ++ [W]).flatten x = wordMap W (wordMap L.flatten x) := by
  rw [List.flatten_append, List.flatten_singleton, wordMap_append]

/-- The prefix of `r + 1` blocks is the prefix of `r` blocks followed by block `r`. -/
theorem take_succ_getD (bs : List (List Bool)) (r : ℕ) (hr : r < bs.length) :
    bs.take (r + 1) = bs.take r ++ [bs.getD r []] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hr, List.getD_eq_getElem _ _ hr]
  rfl

/-- **Anchor bound for an equal-clock block decomposition.**  Blocks `bs` with common counts
`(u, v)` and `A = 3^(7u+10v) < D = 2^(11u+16v)`; `z` a rational fixed point of the concatenation.
Then every block-entry site `s_j = F_{W_0 ⋯ W_{j-1}}(z)` satisfies `s_j (D - A) ≤ B_W` for some
block `W` of the decomposition, where `B_W = D F_W(0)` is its intercept. -/
theorem anchor_blocks (u v : ℕ) (hstrict : 3 ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (bs : List (List Bool)) (hcnt : ∀ W ∈ bs, W.count false = u ∧ W.count true = v)
    (z : ℚ) (hfix : wordMap bs.flatten z = z) :
    ∀ j < bs.length, ∃ W ∈ bs,
      wordMap (bs.take j).flatten z * ((2 : ℚ) ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v)) ≤
        2 ^ (11 * u + 16 * v) * wordMap W 0 := by
  intro j₁ hj₁
  obtain ⟨k, hk⟩ : ∃ k, bs.length = k := ⟨_, rfl⟩
  rw [hk] at hj₁
  have hk0 : 0 < k := by omega
  obtain ⟨A, hA⟩ : ∃ A : ℚ, A = (3 : ℚ) ^ (7 * u + 10 * v) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℚ, D = (2 : ℚ) ^ (11 * u + 16 * v) := ⟨_, rfl⟩
  rw [← hA, ← hD]
  have hAD : A < D := by rw [hA, hD]; exact_mod_cast hstrict
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hDpos : 0 < D := by linarith
  -- each block acts as `y ↦ (A y + B_W) / D`
  have hmap : ∀ W ∈ bs, ∀ y : ℚ, wordMap W y = (A * y + cB W) / D := by
    intro W hW y
    obtain ⟨h1, h2⟩ := hcnt W hW
    have e1 : ((cA W : ℤ) : ℚ) = A := by
      rw [cA_eq, pe_eq_count, h1, h2, hA, Int.cast_pow, Int.cast_ofNat]
    have e2 : ((cD W : ℤ) : ℚ) = D := by
      rw [cD_eq, ke_eq_count, h1, h2, hD, Int.cast_pow, Int.cast_ofNat]
    rw [wordMap_eq, e1, e2]
  have hmem : ∀ r, r < k → bs.getD r [] ∈ bs := by
    intro r hr
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  -- the periodic orbit of block-entry sites
  set x : ℕ → ℚ := fun j => wordMap (bs.take (j % k)).flatten z with hx
  have hper : ∀ j, x (j + k) = x j := by
    intro j
    simp only [hx, Nat.add_mod_right]
  have hstep : ∀ i, D * x (i + 1) = A * x i + (cB (bs.getD (i % k) []) : ℚ) := by
    intro i
    have hr : i % k < k := Nat.mod_lt _ hk0
    have hnext : x (i + 1) = wordMap (bs.getD (i % k) []) (x i) := by
      simp only [hx]
      rw [← wordMap_flatten_append, ← take_succ_getD bs (i % k) (by rw [hk]; exact hr)]
      rcases Nat.lt_or_ge (i % k + 1) k with hlt | hge
      · have : (i + 1) % k = i % k + 1 := by
          rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt hlt]
        rw [this]
      · have he : i % k + 1 = k := by omega
        have : (i + 1) % k = 0 := by
          rw [← Nat.mod_add_mod, he, Nat.mod_self]
        rw [this, he, ← hk, List.take_length, hfix]
        rfl
    rw [hnext, hmap _ (hmem _ hr)]
    field_simp
  -- by contradiction with the strict anchor lemma
  by_contra hcon
  push_neg at hcon
  have hbound : ∀ i, (cB (bs.getD (i % k) []) : ℚ) < x j₁ * (D - A) := by
    intro i
    have hW := hmem _ (Nat.mod_lt i hk0)
    have h := hcon _ hW
    have hj : x j₁ = wordMap (bs.take j₁).flatten z := by
      simp only [hx, Nat.mod_eq_of_lt hj₁]
    rw [hj]
    rw [hmap _ hW, mul_zero, zero_add, mul_div_cancel₀ _ hDpos.ne'] at h
    exact h
  have := FrozenGapAnchor.anchor_upper_strict x (fun _ => A)
    (fun i => (cB (bs.getD (i % k) []) : ℚ)) (fun _ => D) k hk0 hper (fun _ => hA0)
    (fun _ => hAD) hstep (x j₁) hbound j₁
  exact lt_irrefl _ this

/-- A nonempty word has `A ≠ D` (odd versus even). -/
theorem cA_ne_cD (w : List Bool) (hw : w ≠ []) : cA w ≠ cD w := by
  intro h
  have h1 := cA_odd w
  cases w with
  | nil => exact hw rfl
  | cons b w =>
    rw [h] at h1
    cases b
    · rw [cD_cons_false] at h1; omega
    · rw [cD_cons_true] at h1; omega

/-- Every nonempty word has a rational fixed point `B / (D - A)`. -/
theorem fixed_point_exists (w : List Bool) (hw : w ≠ []) : ∃ z : ℚ, wordMap w z = z := by
  have hne : (cD w : ℚ) - cA w ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (cA_ne_cD w hw).symm
  have hD : (cD w : ℚ) ≠ 0 := by exact_mod_cast (cD_pos w).ne'
  refine ⟨cB w / (cD w - cA w), ?_⟩
  rw [wordMap_eq, div_eq_iff hD]
  field_simp
  ring

/-- Non-vacuity: blocks `12`, `21` (`3^17 < 2^27`) with the rational fixed point of `1221`. -/
example : 3 ^ (7 * 1 + 10 * 1) < 2 ^ (11 * 1 + 16 * 1) ∧
    (∀ W ∈ [[false, true], [true, false]], W.count false = 1 ∧ W.count true = 1) ∧
    ∃ z : ℚ, wordMap [[false, true], [true, false]].flatten z = z := by
  refine ⟨by norm_num, ?_, fixed_point_exists _ (by simp)⟩
  intro W hW
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl <;> exact ⟨by simp, by simp⟩

end FrozenGapAnchorCollatz

namespace FrozenGapMaxIntercept

open BalancedFrozenGap

theorem wordMap_append (u v : List Bool) (x : ℚ) :
    wordMap (u ++ v) x = wordMap v (wordMap u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons b u ih => exact ih _

/-- Every composite is increasing. -/
theorem wordMap_mono (w : List Bool) : ∀ y y' : ℚ, y ≤ y' → wordMap w y ≤ wordMap w y' := by
  induction w with
  | nil => intro y y' h; exact h
  | cons b w ih =>
    intro y y' h
    apply ih
    cases b
    · show (2187 * y + 189) / 2048 ≤ (2187 * y' + 189) / 2048
      linarith
    · show (59049 * y + 5103) / 65536 ≤ (59049 * y' + 5103) / 65536
      linarith

/-- The adjacent swap `12 → 21` increases the composite. -/
theorem swap12 (y : ℚ) : wordMap [false, true] y ≤ wordMap [true, false] y := by
  show (59049 * ((2187 * y + 189) / 2048) + 5103) / 65536 ≤
    (2187 * ((59049 * y + 5103) / 65536) + 189) / 2048
  linarith

/-- Moving a letter `1` to the right past a block `2^V` increases the composite. -/
theorem push_one (V : ℕ) : ∀ y : ℚ,
    wordMap (false :: List.replicate V true) y ≤ wordMap (List.replicate V true ++ [false]) y := by
  induction V with
  | zero => intro y; exact le_refl _
  | succ V ih =>
    intro y
    have e1 : false :: List.replicate (V + 1) true = (false :: List.replicate V true) ++ [true] := by
      rw [List.replicate_succ']
      rfl
    have e2 : List.replicate (V + 1) true ++ [false] = List.replicate V true ++ [true, false] := by
      rw [List.replicate_succ', List.append_assoc]
      rfl
    calc wordMap (false :: List.replicate (V + 1) true) y
        = wordMap [true] (wordMap (false :: List.replicate V true) y) := by
          rw [e1, wordMap_append]
      _ ≤ wordMap [true] (wordMap (List.replicate V true ++ [false]) y) :=
          wordMap_mono _ _ _ (ih y)
      _ = wordMap [false, true] (wordMap (List.replicate V true) y) := by
          rw [wordMap_append]
          rfl
      _ ≤ wordMap [true, false] (wordMap (List.replicate V true) y) := swap12 _
      _ = wordMap (List.replicate (V + 1) true ++ [false]) y := by
          rw [e2, wordMap_append]

/-- **Maximal composite.**  Among words with the same letter counts, `2^V 1^U` (all letters `2`
first, then all letters `1`, chronologically) has the largest composite at every point; in
particular the largest intercept `B_W = D F_W(0)`. -/
theorem max_intercept (W : List Bool) : ∀ y : ℚ,
    wordMap W y ≤
      wordMap (List.replicate (W.count true) true ++ List.replicate (W.count false) false) y := by
  induction W with
  | nil => intro y; exact le_refl _
  | cons b W ih =>
    intro y
    cases b
    · have c1 : (false :: W).count false = W.count false + 1 := by simp
      have c2 : (false :: W).count true = W.count true := by simp
      rw [c1, c2]
      calc wordMap (false :: W) y = wordMap W (letterMap false y) := rfl
        _ ≤ wordMap (List.replicate (W.count true) true ++ List.replicate (W.count false) false)
              (letterMap false y) := ih _
        _ = wordMap (List.replicate (W.count false) false)
              (wordMap (false :: List.replicate (W.count true) true) y) := by
            rw [wordMap_append]
            rfl
        _ ≤ wordMap (List.replicate (W.count false) false)
              (wordMap (List.replicate (W.count true) true ++ [false]) y) :=
            wordMap_mono _ _ _ (push_one _ y)
        _ = wordMap (List.replicate (W.count true) true ++
              List.replicate (W.count false + 1) false) y := by
            rw [← wordMap_append, List.append_assoc, List.replicate_succ]
            rfl
    · have c1 : (true :: W).count false = W.count false := by simp
      have c2 : (true :: W).count true = W.count true + 1 := by simp
      rw [c1, c2]
      calc wordMap (true :: W) y = wordMap W (letterMap true y) := rfl
        _ ≤ wordMap (List.replicate (W.count true) true ++ List.replicate (W.count false) false)
              (letterMap true y) := ih _
        _ = wordMap (List.replicate (W.count true + 1) true ++
              List.replicate (W.count false) false) y := by
            rw [List.replicate_succ]
            rfl

/-- Composite of a run of letters `1`. -/
theorem run_one (n : ℕ) : ∀ y : ℚ, wordMap (List.replicate n false) y =
    (2187 / 2048 : ℚ) ^ n * y + 7 / 81 * ∑ j ∈ Finset.range n, (2187 / 2048 : ℚ) ^ (j + 1) := by
  induction n with
  | zero => intro y; simp [wordMap]
  | succ n ih =>
    intro y
    rw [List.replicate_succ]
    show wordMap (List.replicate n false) ((2187 * y + 189) / 2048) = _
    rw [ih, Finset.sum_range_succ]
    ring

/-- Composite of a run of letters `2`. -/
theorem run_two (n : ℕ) : ∀ y : ℚ, wordMap (List.replicate n true) y =
    (59049 / 65536 : ℚ) ^ n * y + 7 / 81 * ∑ j ∈ Finset.range n, (59049 / 65536 : ℚ) ^ (j + 1) := by
  induction n with
  | zero => intro y; simp [wordMap]
  | succ n ih =>
    intro y
    rw [List.replicate_succ]
    show wordMap (List.replicate n true) ((59049 * y + 5103) / 65536) = _
    rw [ih, Finset.sum_range_succ]
    ring

/-- **Closed form of the maximal intercept**: `F_{2^V 1^U}(0) = (7/81) (Σ_{j=1}^U a^j +
a^U Σ_{j=1}^V b^j)`, `a = 2187/2048`, `b = 59049/65536`. -/
theorem max_intercept_formula (U V : ℕ) :
    wordMap (List.replicate V true ++ List.replicate U false) 0 =
      7 / 81 * (∑ j ∈ Finset.range U, (2187 / 2048 : ℚ) ^ (j + 1) +
        (2187 / 2048 : ℚ) ^ U * ∑ j ∈ Finset.range V, (59049 / 65536 : ℚ) ^ (j + 1)) := by
  rw [wordMap_append, run_two, run_one]
  ring

/-- Example: `12` and `21` (counts `(1,1)`): `F_{12}(0) ≤ F_{21}(0)`. -/
example : wordMap [false, true] 0 ≤ wordMap [true, false] 0 := swap12 0

end FrozenGapMaxIntercept

namespace FrozenGapAnchorMax

open BalancedFrozenGap

/-- **Explicit anchor bound.**  Blocks `bs` with common counts `(u, v)`, `A = 3^(7u+10v) <
D = 2^(11u+16v)`, `z` a rational fixed point of the concatenation, and a block-entry site
`≥ q`: then `q (D - A) ≤ D F_{2^v 1^u}(0) = B_{2^v 1^u}`. -/
theorem anchor_extremal (u v : ℕ) (hstrict : 3 ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (bs : List (List Bool)) (hcnt : ∀ W ∈ bs, W.count false = u ∧ W.count true = v)
    (z : ℚ) (hfix : wordMap bs.flatten z = z) (q : ℚ) (j : ℕ) (hj : j < bs.length)
    (hq : q ≤ wordMap (bs.take j).flatten z) :
    q * ((2 : ℚ) ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v)) ≤
      2 ^ (11 * u + 16 * v) * wordMap (List.replicate v true ++ List.replicate u false) 0 := by
  obtain ⟨W, hW, h⟩ := FrozenGapAnchorCollatz.anchor_blocks u v hstrict bs hcnt z hfix j hj
  have hmax := FrozenGapMaxIntercept.max_intercept W 0
  rw [(hcnt W hW).1, (hcnt W hW).2] at hmax
  have hδ : (0 : ℚ) ≤ (2 : ℚ) ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v) := by
    have : ((3 ^ (7 * u + 10 * v) : ℕ) : ℚ) < ((2 ^ (11 * u + 16 * v) : ℕ) : ℚ) := by
      exact_mod_cast hstrict
    push_cast at this
    linarith
  have hD : (0 : ℚ) ≤ (2 : ℚ) ^ (11 * u + 16 * v) := by positivity
  calc q * ((2 : ℚ) ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v))
      ≤ wordMap (bs.take j).flatten z * ((2 : ℚ) ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v)) :=
        mul_le_mul_of_nonneg_right hq hδ
    _ ≤ 2 ^ (11 * u + 16 * v) * wordMap W 0 := h
    _ ≤ 2 ^ (11 * u + 16 * v) * wordMap (List.replicate v true ++ List.replicate u false) 0 :=
        mul_le_mul_of_nonneg_left hmax hD

/-- Non-vacuity: blocks `12`, `21` with the rational fixed point of `1221`. -/
example : 3 ^ (7 * 1 + 10 * 1) < 2 ^ (11 * 1 + 16 * 1) ∧
    (∀ W ∈ [[false, true], [true, false]], W.count false = 1 ∧ W.count true = 1) ∧
    ∃ z : ℚ, wordMap [[false, true], [true, false]].flatten z = z := by
  refine ⟨by norm_num, ?_, FrozenGapAnchorCollatz.fixed_point_exists _ (by simp)⟩
  intro W hW
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl <;> exact ⟨by simp, by simp⟩

end FrozenGapAnchorMax

open BalancedFrozenGap in
theorem solution (u v : ℕ) (hstrict : 3 ^ (7 * u + 10 * v) < 2 ^ (11 * u + 16 * v))
    (bs : List (List Bool)) (hcnt : ∀ W ∈ bs, W.count false = u ∧ W.count true = v)
    (z : ℚ) (hfix : wordMap bs.flatten z = z) (q : ℚ) (j : ℕ) (hj : j < bs.length)
    (hq : q ≤ wordMap (bs.take j).flatten z) :
    q * ((2 : ℚ) ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v)) ≤
      2 ^ (11 * u + 16 * v) * wordMap (List.replicate v true ++ List.replicate u false) 0 :=
  FrozenGapAnchorMax.anchor_extremal u v hstrict bs hcnt z hfix q j hj hq
