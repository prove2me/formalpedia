-- Prove2me | solution 1 for syracuse_run_entry_valuation
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T17:58:04.297703+00:00
-- url     : https://prove2.me/submissions/0c43d27b-e4a8-4d8a-af02-0651c63ee01d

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


lemma syRun_ones (k : ℕ) : ∀ (m x : ℕ) (rest : List ℕ),
    SyRun k x (List.replicate m 1 ++ rest) →
    ∃ y : ℕ, 2 ^ m * (y + k) = 3 ^ m * (x + k) ∧ SyRun k y rest := by
  intro m
  induction m with
  | zero => intro x rest h; exact ⟨x, by simp, by simpa using h⟩
  | succ m ih =>
    intro x rest h
    rw [List.replicate_succ, List.cons_append] at h
    obtain ⟨y1, _, hy1, h1⟩ := h
    obtain ⟨y, hy, hr⟩ := ih y1 rest h1
    refine ⟨y, ?_, hr⟩
    have e : 2 * (y1 + k) = 3 * (x + k) := by simp at hy1; omega
    calc 2 ^ (m + 1) * (y + k) = 2 * (2 ^ m * (y + k)) := by ring
      _ = 2 * (3 ^ m * (y1 + k)) := by rw [hy]
      _ = 3 ^ m * (2 * (y1 + k)) := by ring
      _ = 3 ^ m * (3 * (x + k)) := by rw [e]
      _ = 3 ^ (m + 1) * (x + k) := by ring

/-- Exact valuation at a run entry, with the state after the run. -/
lemma syRun_run_entry (k x m b : ℕ) (t : List ℕ) (hk : Odd k) (hb : 2 ≤ b)
    (h : SyRun k x (List.replicate m 1 ++ b :: t)) :
    ∃ y y' : ℕ, Odd y ∧ 2 ^ m * (y + k) = 3 ^ m * (x + k) ∧
      2 ^ b * y' = 3 * y + k ∧ SyRun k y' t ∧
      2 ^ (m + 1) ∣ x + k ∧ ¬ 2 ^ (m + 2) ∣ x + k := by
  obtain ⟨y, hy, hr⟩ := syRun_ones k m x (b :: t) h
  obtain ⟨y', hy'odd, hy', hr'⟩ := hr
  -- y is odd: it is the state before the run's last row; recover from the row equation
  have h4 : 4 ∣ 3 * y + k := by
    have : 4 ∣ 2 ^ b := by
      have : (2:ℕ) ^ 2 ∣ 2 ^ b := pow_dvd_pow 2 hb
      simpa using this
    rw [← hy']
    exact Dvd.dvd.mul_right this y'
  have hk2 : k % 2 = 1 := Nat.odd_iff.mp hk
  have hyodd : Odd y := Nat.odd_iff.mpr (by omega)
  have h2 : 2 ∣ y + k := by omega
  have h4' : ¬ 4 ∣ y + k := by omega
  refine ⟨y, y', hyodd, hy, hy', hr', ?_, ?_⟩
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


end SyracuseRunAux

open SyracuseRunAux in
/-- Run-entry valuation.  The word `w` is realized from the odd state `x₀` for the map
`x ↦ (3x + k) / 2 ^ v₂(3x + k)`, `k` odd (oddness of `x₀` is not assumed; it follows from the
hypotheses): for every prefix `u = w.take (i+1)` the number
`3 ^ |u| * x₀ + k * C u` equals `2 ^ (u.sum) * y` with `y` odd.  If `w` consists of `a - 1` ones
followed by a letter `b ≥ 2`, then `v₂(x₀ + k) = a`. -/
theorem solution (k x₀ a b : ℕ) (t w : List ℕ) (hk : Odd k)
    (hreal : ∀ i < w.length, ∃ y : ℕ, Odd y ∧
      2 ^ (w.take (i + 1)).sum * y =
        3 ^ (w.take (i + 1)).length * x₀ + k * syracuseAffineConstant (w.take (i + 1)))
    (ha : 1 ≤ a) (hw : w = List.replicate (a - 1) 1 ++ b :: t) (hb : 2 ≤ b) :
    2 ^ a ∣ x₀ + k ∧ ¬ 2 ^ (a + 1) ∣ x₀ + k := by
  have hrun := syRun_of_prefix k w x₀ hreal
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  rw [hw, Nat.add_sub_cancel] at hrun
  obtain ⟨y, y', _, _, _, _, hd, hnd⟩ := syRun_run_entry k x₀ m b t hk hb hrun
  exact ⟨hd, hnd⟩
