-- Prove2me | solution 1 for syracuse_run_growth
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T18:14:27.714843+00:00
-- url     : https://prove2.me/submissions/0689053a-30f9-43dc-9551-e01c9e021f5b

import Mathlib
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

namespace SyracuseRunAux

/-- Helper: `SyRun k x w` says the valuation word `w` is realized from the odd state `x` by
`x ↦ (3x + k) / 2 ^ a`, with every intermediate state an odd natural number. -/
def SyRun (k : ℕ) : ℕ → List ℕ → Prop
  | _, [] => True
  | x, a :: t => ∃ y : ℕ, Odd y ∧ 2 ^ a * y = 3 * x + k ∧ SyRun k y t

lemma syRun_of_prefix (k : ℕ) : ∀ (w : List ℕ) (x : ℕ),
    (∀ i < w.length, ∃ y : ℕ, Odd y ∧
      2 ^ (w.take (i + 1)).sum * y =
        3 ^ (w.take (i + 1)).length * x + k * syracuseAffineConstant (w.take (i + 1))) →
    SyRun k x w := by
  intro w
  induction w with
  | nil => intro x _; trivial
  | cons a t ih =>
    intro x h
    obtain ⟨y, hyodd, hy⟩ := h 0 (by simp)
    simp [syracuseAffineConstant] at hy
    refine ⟨y, hyodd, by simpa using hy, ?_⟩
    apply ih
    intro i hi
    obtain ⟨z, hzodd, hz⟩ := h (i + 1) (by simpa using hi)
    refine ⟨z, hzodd, ?_⟩
    simp only [List.take_succ_cons, List.sum_cons, List.length_cons, syracuseAffineConstant] at hz
    have e : 2 ^ a * (2 ^ (t.take (i + 1)).sum * z) =
        2 ^ a * (3 ^ (t.take (i + 1)).length * y + k * syracuseAffineConstant (t.take (i + 1))) := by
      calc 2 ^ a * (2 ^ (t.take (i + 1)).sum * z)
          = 2 ^ (a + (t.take (i + 1)).sum) * z := by rw [pow_add]; ring
        _ = 3 ^ ((t.take (i + 1)).length + 1) * x +
            k * (3 ^ (t.take (i + 1)).length + 2 ^ a * syracuseAffineConstant (t.take (i + 1))) := hz
        _ = 3 ^ (t.take (i + 1)).length * (3 * x + k) +
            2 ^ a * (k * syracuseAffineConstant (t.take (i + 1))) := by ring
        _ = 3 ^ (t.take (i + 1)).length * (2 ^ a * y) +
            2 ^ a * (k * syracuseAffineConstant (t.take (i + 1))) := by rw [hy]
        _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_left (by positivity) e


lemma syRun_ones (k : ℕ) : ∀ (m x : ℕ) (rest : List ℕ), Odd x →
    SyRun k x (List.replicate m 1 ++ rest) →
    ∃ y : ℕ, Odd y ∧ 2 ^ m * (y + k) = 3 ^ m * (x + k) ∧ SyRun k y rest := by
  intro m
  induction m with
  | zero => intro x rest hx h; exact ⟨x, hx, by simp, by simpa using h⟩
  | succ m ih =>
    intro x rest _ h
    rw [List.replicate_succ, List.cons_append] at h
    obtain ⟨y1, hy1odd, hy1, h1⟩ := h
    obtain ⟨y, hyodd, hy, hr⟩ := ih y1 rest hy1odd h1
    refine ⟨y, hyodd, ?_, hr⟩
    have e : 2 * (y1 + k) = 3 * (x + k) := by simp at hy1; omega
    calc 2 ^ (m + 1) * (y + k) = 2 * (2 ^ m * (y + k)) := by ring
      _ = 2 * (3 ^ m * (y1 + k)) := by rw [hy]
      _ = 3 ^ m * (2 * (y1 + k)) := by ring
      _ = 3 ^ m * (3 * (x + k)) := by rw [e]
      _ = 3 ^ (m + 1) * (x + k) := by ring

/-- Exact valuation at a run entry, with the state after the run. -/
lemma syRun_run_entry (k x m b : ℕ) (t : List ℕ) (hk : Odd k) (hx : Odd x) (hb : 2 ≤ b)
    (h : SyRun k x (List.replicate m 1 ++ b :: t)) :
    ∃ y y' : ℕ, Odd y' ∧ 2 ^ m * (y + k) = 3 ^ m * (x + k) ∧
      2 ^ b * y' = 3 * y + k ∧ SyRun k y' t ∧
      2 ^ (m + 1) ∣ x + k ∧ ¬ 2 ^ (m + 2) ∣ x + k := by
  obtain ⟨y, _, hy, hr⟩ := syRun_ones k m x (b :: t) hx h
  obtain ⟨y', hy'odd, hy', hr'⟩ := hr
  -- y is odd: it is the state before the run's last row; recover from the row equation
  have h4 : 4 ∣ 3 * y + k := by
    have : 4 ∣ 2 ^ b := by
      have : (2:ℕ) ^ 2 ∣ 2 ^ b := pow_dvd_pow 2 hb
      simpa using this
    rw [← hy']
    exact Dvd.dvd.mul_right this y'
  have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk
  have h2 : 2 ∣ y + k := by omega
  have h4' : ¬ 4 ∣ y + k := by omega
  refine ⟨y, y', hy'odd, hy, hy', hr', ?_, ?_⟩
  · have hc : Nat.Coprime (2 ^ (m + 1)) (3 ^ m) := Nat.Coprime.pow _ _ (by norm_num)
    have hd : 2 ^ (m + 1) ∣ 3 ^ m * (x + k) := by
      rw [← hy]
      obtain ⟨c, hc'⟩ := h2
      exact ⟨c, by rw [hc']; ring⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_left hc hd)
  · intro hd
    apply h4'
    have hd' : 2 ^ m * 4 ∣ 2 ^ m * (y + k) := by
      rw [hy]
      have : 2 ^ (m + 2) = 2 ^ m * 4 := by ring
      rw [← this]
      exact dvd_mul_of_dvd_right hd _
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity) hd'



lemma syRun_split (k : ℕ) (hk : Odd k) : ∀ (w : List ℕ) (x : ℕ), Odd x → SyRun k x w →
    w = List.replicate w.length 1 ∨
      ∃ (m b : ℕ) (t : List ℕ), w = List.replicate m 1 ++ b :: t ∧ 2 ≤ b := by
  intro w
  induction w with
  | nil => intro x _ _; left; simp
  | cons c w' ih =>
    intro x hx h
    obtain ⟨y, hyodd, hy, hr⟩ := h
    have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk
    have hx2 : x % 2 = 1 := Nat.odd_iff.mp hx
    have hy2 : y % 2 = 1 := Nat.odd_iff.mp hyodd
    by_cases hc : 2 ≤ c
    · right; exact ⟨0, c, w', by simp, hc⟩
    · have hc1 : c = 1 := by
        rcases Nat.lt_or_ge c 1 with h0 | h1
        · have : c = 0 := by omega
          subst this
          simp at hy
          omega
        · omega
      subst hc1
      rcases ih y hyodd hr with h1 | ⟨m, b, t, ht, hb⟩
      · left
        rw [List.length_cons, List.replicate_succ]
        congr 1
      · right
        exact ⟨m + 1, b, t, by rw [ht]; simp [List.replicate_succ], hb⟩

lemma log_le_of_dvd (a X : ℕ) (hX : 0 < X) (hd : 2 ^ a ∣ X) :
    (a : ℝ) ≤ Real.logb 2 (X : ℝ) := by
  have h1 : 2 ^ a ≤ X := Nat.le_of_dvd hX hd
  have h2 : ((2 : ℝ) ^ a) ≤ (X : ℝ) := by exact_mod_cast h1
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hX)]
  simpa using h2

lemma log_growth (a X X' : ℕ) (hX : 0 < X) (hX' : 0 < X') (h : 2 ^ a * X' ≤ 3 ^ a * X) :
    (a : ℝ) + Real.logb 2 (X' : ℝ) ≤ a * Real.logb 2 3 + Real.logb 2 (X : ℝ) := by
  have h2 : ((2 : ℝ) ^ a * X') ≤ (3 : ℝ) ^ a * X := by exact_mod_cast h
  have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
  rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow] at h3
  simpa using h3


lemma delta_gt_one : 1 < Real.logb 2 3 := by
  rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  norm_num

lemma big_count_run (m b : ℕ) (t : List ℕ) (hb : 2 ≤ b) :
    ((List.replicate m 1 ++ b :: t).filter (fun a => 2 ≤ a)).length =
      (t.filter (fun a => 2 ≤ a)).length + 1 := by
  have h : (List.replicate m 1).filter (fun a => 2 ≤ a) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    rw [List.eq_of_mem_replicate ha]
    decide
  rw [List.filter_append, h]
  simp [hb]

lemma ones_case (k : ℕ) (hk : Odd k) (n x r : ℕ) (hx : Odd x)
    (h : SyRun k x (List.replicate n 1)) :
    (Real.logb 2 3 - 1) * (n : ℝ) ≤
      (Real.logb 2 3 ^ (r + 1) - 1) * Real.logb 2 ((x : ℝ) + k) := by
  have hδ := delta_gt_one
  have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk
  have hx2 : x % 2 = 1 := Nat.odd_iff.mp hx
  obtain ⟨y, hyodd, hy, _⟩ := syRun_ones k n x [] hx (by simpa using h)
  have hy2 : y % 2 = 1 := Nat.odd_iff.mp hyodd
  have h2 : 2 ∣ y + k := by omega
  have hc : Nat.Coprime (2 ^ (n + 1)) (3 ^ n) := Nat.Coprime.pow _ _ (by norm_num)
  have hd : 2 ^ (n + 1) ∣ 3 ^ n * (x + k) := by
    rw [← hy]
    obtain ⟨c, hc'⟩ := h2
    exact ⟨c, by rw [hc']; ring⟩
  have hd' : 2 ^ (n + 1) ∣ x + k := Nat.Coprime.dvd_of_dvd_mul_left hc hd
  have hpos : 0 < x + k := by omega
  have hT := log_le_of_dvd (n + 1) (x + k) hpos hd'
  push_cast at hT
  have hT0 : 0 ≤ Real.logb 2 ((x : ℝ) + k) := by
    apply Real.logb_nonneg (by norm_num)
    have : (1 : ℕ) ≤ x + k := hpos
    exact_mod_cast this
  have hpow : Real.logb 2 3 ≤ Real.logb 2 3 ^ (r + 1) := le_self_pow₀ hδ.le (by omega)
  have hn : (n : ℝ) ≤ Real.logb 2 ((x : ℝ) + k) := by linarith
  have h1 : (Real.logb 2 3 - 1) * (n : ℝ) ≤ (Real.logb 2 3 - 1) * Real.logb 2 ((x : ℝ) + k) :=
    mul_le_mul_of_nonneg_left hn (by linarith)
  have h3 : (Real.logb 2 3 - 1) * Real.logb 2 ((x : ℝ) + k) ≤
      (Real.logb 2 3 ^ (r + 1) - 1) * Real.logb 2 ((x : ℝ) + k) :=
    mul_le_mul_of_nonneg_right (by linarith) hT0
  linarith


lemma syRun_growth_bound (k : ℕ) (hk : Odd k) :
    ∀ (r : ℕ) (w : List ℕ) (x : ℕ), Odd x → SyRun k x w →
      (w.filter (fun a => 2 ≤ a)).length ≤ r →
      (Real.logb 2 3 - 1) * (w.length : ℝ) ≤
        (Real.logb 2 3 ^ (r + 1) - 1) * Real.logb 2 ((x : ℝ) + k) := by
  have hδ := delta_gt_one
  intro r
  induction r with
  | zero =>
    intro w x hx h hr
    rcases syRun_split k hk w x hx h with hw | ⟨m, b, t, hw, hb⟩
    · rw [hw] at h ⊢
      simpa using ones_case k hk w.length x 0 hx h
    · rw [hw, big_count_run m b t hb] at hr
      omega
  | succ r ih =>
    intro w x hx h hr
    rcases syRun_split k hk w x hx h with hw | ⟨m, b, t, hw, hb⟩
    · rw [hw] at h ⊢
      simpa using ones_case k hk w.length x (r + 1) hx h
    · subst hw
      rw [big_count_run m b t hb] at hr
      obtain ⟨y, y', hy'odd, hy, hy', hrt, hd, _⟩ := syRun_run_entry k x m b t hk hx hb h
      have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk
      have hx2 : x % 2 = 1 := Nat.odd_iff.mp hx
      have hy'2 : y' % 2 = 1 := Nat.odd_iff.mp hy'odd
      have hxpos : 0 < x + k := by omega
      have hy'pos : 0 < y' + k := by omega
      -- growth over the first run
      have h2b : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hy'le : 2 * y' ≤ 3 * y + k := by
        calc 2 * y' ≤ 2 ^ b * y' := Nat.mul_le_mul_right y' h2b
          _ = 3 * y + k := hy'
      have hgrow : 2 ^ (m + 1) * (y' + k) ≤ 3 ^ (m + 1) * (x + k) := by
        calc 2 ^ (m + 1) * (y' + k) = 2 ^ m * (2 * (y' + k)) := by ring
          _ ≤ 2 ^ m * (3 * (y + k)) := Nat.mul_le_mul_left _ (by omega)
          _ = 3 * (2 ^ m * (y + k)) := by ring
          _ = 3 * (3 ^ m * (x + k)) := by rw [hy]
          _ = 3 ^ (m + 1) * (x + k) := by ring
      have hG := log_growth (m + 1) (x + k) (y' + k) hxpos hy'pos hgrow
      have hA := log_le_of_dvd (m + 1) (x + k) hxpos hd
      have hT0 : 0 ≤ Real.logb 2 ((x : ℝ) + k) := by
        apply Real.logb_nonneg (by norm_num)
        have : (1 : ℕ) ≤ x + k := hxpos
        exact_mod_cast this
      push_cast at hG hA
      have hIH := ih t y' hy'odd hrt (by omega)
      -- notation
      set δ := Real.logb 2 3 with hδdef
      set T := Real.logb 2 ((x : ℝ) + k) with hT
      set T' := Real.logb 2 ((y' : ℝ) + k) with hT'
      set a : ℝ := (m : ℝ) + 1 with ha
      set D := δ ^ (r + 1) with hD
      have hD1 : 1 ≤ D := one_le_pow₀ hδ.le
      have hlen : ((List.replicate m 1 ++ b :: t).length : ℝ) = a + (t.length : ℝ) := by
        simp [ha]
        ring
      rw [hlen, pow_succ]
      have h1 : (D - 1) * T' ≤ (D - 1) * (T + a * (δ - 1)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        linarith
      have h2 : D * (δ - 1) * a ≤ D * (δ - 1) * T :=
        mul_le_mul_of_nonneg_left hA (by nlinarith)
      linarith [h1, h2, hIH]


end SyracuseRunAux

open SyracuseRunAux in
/-- Growth of a realized valuation word with at most `r` letters `≥ 2`, for the map
`x ↦ (3x + k) / 2 ^ v₂(3x + k)` with `k` odd.  The word `w` is realized from the odd state `x₀`
if for every prefix `u = w.take (i+1)` the number `3 ^ |u| * x₀ + k * C u` equals `2 ^ (u.sum) * y`
with `y` odd.  Writing `δ = log₂ 3` and `N = |w|`: `(δ - 1) * N ≤ (δ ^ (r + 1) - 1) * log₂ (x₀ + k)`. -/
theorem solution (k x₀ r : ℕ) (w : List ℕ) (hk : Odd k) (hx : Odd x₀)
    (hreal : ∀ i < w.length, ∃ y : ℕ, Odd y ∧
      2 ^ (w.take (i + 1)).sum * y =
        3 ^ (w.take (i + 1)).length * x₀ + k * syracuseAffineConstant (w.take (i + 1)))
    (hr : (w.filter (fun a => 2 ≤ a)).length ≤ r) :
    (Real.logb 2 3 - 1) * (w.length : ℝ) ≤
      (Real.logb 2 3 ^ (r + 1) - 1) * Real.logb 2 ((x₀ : ℝ) + k) :=
  syRun_growth_bound k hk r w x₀ hx (syRun_of_prefix k w x₀ hreal) hr
