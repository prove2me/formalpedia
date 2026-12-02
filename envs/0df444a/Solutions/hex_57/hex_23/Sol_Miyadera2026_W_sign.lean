-- Prove2me | solution 1 for Miyadera2026.W_sign
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:14:46.086649+00:00
-- url     : https://prove2.me/submissions/75e731ef-04fd-4148-a234-66ad54e5d7ee

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_12.hex_50.Def_Miyadera2026_Defs
import Theorems.hex_6b.hex_91.Thm_Miyadera2026_W_formula

set_option autoImplicit false
open Miyadera2026
namespace Round5WSign4d70f4a7

private abbrev f (n : ℕ) : ℤ := Nat.fib n

private theorem f_nonneg (n : ℕ) : 0 ≤ f n := Int.natCast_nonneg _

private theorem f_mono {a b : ℕ} (h : a ≤ b) : f a ≤ f b := by
  exact_mod_cast Nat.fib_mono h

private theorem f_rec (n : ℕ) : f (n + 2) = f n + f (n + 1) := by
  exact_mod_cast (Nat.fib_add_two (n := n))

private theorem f_third_lt (n : ℕ) (hn : 3 ≤ n) : f (n + 3) < 5 * f n := by
  have hp : f (n - 1) < f n := by
    exact_mod_cast ((Nat.fib_lt_fib (m := n - 1) (by omega)).mpr (by omega))
  have h1 : f (n + 1) = f (n - 1) + f n := by
    exact_mod_cast (Nat.fib_add_one (n := n) (by omega))
  have h2 := f_rec n
  have h3 : f (n + 3) = f (n + 1) + f (n + 2) := by
    simpa [Nat.add_assoc] using f_rec (n + 1)
  omega

private theorem f_third_ge (n : ℕ) : 3 * f n ≤ f (n + 3) := by
  have h1 := f_mono (show n ≤ n + 1 by omega)
  have h2 := f_rec n
  have h3 : f (n + 3) = f (n + 1) + f (n + 2) := by
    simpa [Nat.add_assoc] using f_rec (n + 1)
  omega

private theorem fz_nat (n : ℕ) : fibZ (n : ℤ) = f n := by simp [fibZ]

private theorem fz_prev_nonneg (n : ℕ) : 0 ≤ fibZ ((n : ℤ) - 1) := by
  cases n with
  | zero => decide
  | succ n =>
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, fz_nat]
    exact f_nonneg n

private theorem lucas_plus (n : ℕ) : lucas ((n : ℤ) + 1) = f n + f (n + 2) := by
  unfold lucas
  rw [show (n : ℤ) + 1 - 1 = n by omega]
  rw [show (n : ℤ) + 1 + 1 = ((n + 2 : ℕ) : ℤ) by omega]
  rw [fz_nat, fz_nat]

private theorem g0 (m : ℕ) : g 0 m = f m + f (m + 2) := by
  simpa [g] using lucas_plus m

private theorem g1 (m : ℕ) : g 1 m = fibZ ((m : ℤ) - 1) := by simp [g]

private theorem g2 (m : ℕ) : g 2 m = -f (m + 3) := by
  have h : fibZ ((m : ℤ) + 3) = f (m + 3) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using fz_nat (m + 3)
  simp [g, h]

private theorem g3 (m : ℕ) : g 3 m = f m + f (m + 2) := by
  simpa [g] using lucas_plus m

private theorem g4 (m : ℕ) : g 4 m = fibZ ((m : ℤ) - 1) := by simp [g]

private theorem g_zero_lower (m : ℕ) : -2 ≤ g m 0 := by
  unfold g
  split_ifs <;> decide

private theorem g_one_lower (m : ℕ) : -3 ≤ g m 1 := by
  unfold g
  split_ifs <;> decide

private theorem g_two_upper (m : ℕ) : g m 2 ≤ 4 := by
  unfold g
  split_ifs <;> decide

private theorem g_three_lower (m : ℕ) : -8 ≤ g m 3 := by
  unfold g
  split_ifs <;> decide

private theorem g_four_lower (m : ℕ) : -13 ≤ g m 4 := by
  unfold g
  split_ifs <;> decide

private theorem g_lower (m x : ℕ) : -f (x + 3) ≤ g m x := by
  have hf := f_nonneg (x + 3)
  have hx : fibZ ((x : ℤ) + 3) = f (x + 3) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using fz_nat (x + 3)
  unfold g
  split_ifs
  · rw [lucas_plus]
    have h0 := f_nonneg x
    have h2 := f_nonneg (x + 2)
    omega
  · have h0 := fz_prev_nonneg x
    omega
  · rw [hx]

def val (L M : ℕ) : ℤ := 2 * f L * f M + g M L + g L M

theorem val_comm (L M : ℕ) : val L M = val M L := by
  unfold val
  ring

private theorem val_small_pos (L M : ℕ) (hL : L ≤ 4) (hs : 6 ≤ L + M)
    (hl : L ≠ 2) (hm : M ≠ 2) : 0 < val L M := by
  interval_cases L
  · have hb := f_mono (show 6 ≤ M by omega)
    change (8 : ℤ) ≤ f M at hb
    have hg := g_zero_lower M
    have h2 := f_nonneg (M + 2)
    change 0 < 2 * 0 * f M + g M 0 + g 0 M
    rw [g0]
    nlinarith
  · have hb := f_mono (show 5 ≤ M by omega)
    change (5 : ℤ) ≤ f M at hb
    have hg := g_one_lower M
    have hp := fz_prev_nonneg M
    change 0 < 2 * 1 * f M + g M 1 + g 1 M
    rw [g1]
    nlinarith
  · exact (hl rfl).elim
  · have hb := f_mono (show 3 ≤ M by omega)
    change (2 : ℤ) ≤ f M at hb
    have hg := g_three_lower M
    have h2 := f_nonneg (M + 2)
    change 0 < 2 * 2 * f M + g M 3 + g 3 M
    rw [g3]
    nlinarith
  · by_cases hM : M = 3
    · subst M
      decide
    · have hb := f_mono (show 4 ≤ M by omega)
      change (3 : ℤ) ≤ f M at hb
      have hg := g_four_lower M
      have hp := fz_prev_nonneg M
      change 0 < 2 * 3 * f M + g M 4 + g 4 M
      rw [g4]
      nlinarith

theorem val_pos (L M : ℕ) (hs : 6 ≤ L + M) (hl : L ≠ 2) (hm : M ≠ 2) :
    0 < val L M := by
  by_cases hL : L ≤ 4
  · exact val_small_pos L M hL hs hl hm
  by_cases hM : M ≤ 4
  · rw [val_comm]
    exact val_small_pos M L hM (by omega) hm hl
  have ha := f_mono (show 5 ≤ L by omega)
  have hb := f_mono (show 5 ≤ M by omega)
  change (5 : ℤ) ≤ f L at ha
  change (5 : ℤ) ≤ f M at hb
  have hga := g_lower M L
  have hgb := g_lower L M
  have hfa := f_third_lt L (by omega)
  have hfb := f_third_lt M (by omega)
  have hprod := mul_nonneg (show 0 ≤ f L - 5 by omega) (show 0 ≤ f M - 5 by omega)
  unfold val
  nlinarith

theorem val_two_neg (M : ℕ) (hM : 4 ≤ M) : val 2 M < 0 := by
  by_cases hm : M = 4
  · subst M
    decide
  have hb := f_mono (show 5 ≤ M by omega)
  change (5 : ℤ) ≤ f M at hb
  have hg := g_two_upper M
  have h3 := f_third_ge M
  change 2 * 1 * f M + g M 2 + g 2 M < 0
  rw [g2]
  nlinarith

end Round5WSign4d70f4a7
open Miyadera2026 Round5WSign4d70f4a7
private theorem sign_from_formula (n : ℕ) (hn : 7 ≤ n) (i : Fin n)
    (hform : W n i = 2 * fibZ i.val * fibZ (n - 1 - i.val) + g (n - 1 - i.val) i.val +
      g i.val (n - 1 - i.val)) :
    ((i.val = 2 ∨ i.val + 3 = n) → W n i < 0) ∧
      (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < W n i) := by
  have hs : 6 ≤ i.val + (n - 1 - i.val) := by omega
  have hval : W n i = val i.val (n - 1 - i.val) := by
    have hc : ((n - 1 - i.val : ℕ) : ℤ) = (n : ℤ) - 1 - (i.val : ℤ) := by omega
    rw [← hc] at hform
    simpa only [val, fz_nat] using hform
  rw [hval]
  constructor
  · rintro (hi | hi)
    · rw [hi]
      exact val_two_neg _ (by omega)
    · have hm : n - 1 - i.val = 2 := by omega
      rw [hm, val_comm]
      exact val_two_neg _ (by omega)
  · intro hi
    apply val_pos _ _ hs
    · intro he
      exact hi (Or.inl he)
    · intro he
      apply hi
      right
      omega
theorem solution (n : ℕ) (hn : 7 ≤ n) (i : Fin n) :
    ((i.val = 2 ∨ i.val + 3 = n) → W n i < 0) ∧
      (¬ (i.val = 2 ∨ i.val + 3 = n) → 0 < W n i) := by
  exact sign_from_formula n hn i (Miyadera2026.W_formula n i)
