-- Prove2me | solution 1 for MindUpload.BaselineCollision.exactSharedLogWithShiftedTemplates
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T09:05:26.575053+00:00
-- url     : https://prove2.me/submissions/7213817a-a8b1-43a4-93c2-9721af25d010

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring


def compatible (x : ℝ × ℝ × ℝ) (r : ℝ × ℝ × ℝ) (e : ℝ) : Prop :=
  ∃ c : ℝ, |r.1-x.1-c|+|r.2.1-x.2.1-c|+|r.2.2-x.2.2-c| ≤ e

theorem solution (x y : ℝ × ℝ × ℝ) (e f : ℝ)
    (he : 0 ≤ e) (hf : 0 ≤ f) :
    let a := x.1-y.1
    let b := x.2.1-y.2.1
    let c := x.2.2-y.2.2
    (∃ r : ℝ × ℝ × ℝ, compatible x r e ∧ compatible y r f) ↔
      |a-b| ≤ e+f ∧ |a-c| ≤ e+f ∧ |b-c| ≤ e+f := by
  obtain ⟨x1, x2, x3⟩ := x
  obtain ⟨y1, y2, y3⟩ := y
  dsimp only
  unfold compatible
  have habs : ∀ t s : ℝ, 0 ≤ t → |t * s| = t * |s| := fun t s ht => by
    rw [abs_mul, abs_of_nonneg ht]
  constructor
  · rintro ⟨⟨r1, r2, r3⟩, ⟨c1, h1⟩, ⟨c2, h2⟩⟩
    dsimp only at h1 h2
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
      linarith [le_abs_self (r1 - x1 - c1), neg_abs_le (r1 - x1 - c1),
        le_abs_self (r2 - x2 - c1), neg_abs_le (r2 - x2 - c1),
        le_abs_self (r3 - x3 - c1), neg_abs_le (r3 - x3 - c1),
        le_abs_self (r1 - y1 - c2), neg_abs_le (r1 - y1 - c2),
        le_abs_self (r2 - y2 - c2), neg_abs_le (r2 - y2 - c2),
        le_abs_self (r3 - y3 - c2), neg_abs_le (r3 - y3 - c2)]
  · rintro ⟨hab, hac, hbc⟩
    set a := x1 - y1 with ha
    set b := x2 - y2 with hb
    set c := x3 - y3 with hc
    have key : ∀ m : ℝ, |a - m| + |b - m| + |c - m| ≤ e + f →
        ∃ r : ℝ × ℝ × ℝ,
          (∃ c0 : ℝ, |r.1 - x1 - c0| + |r.2.1 - x2 - c0| + |r.2.2 - x3 - c0| ≤ e) ∧
          (∃ c0 : ℝ, |r.1 - y1 - c0| + |r.2.1 - y2 - c0| + |r.2.2 - y3 - c0| ≤ f) := by
      intro m hm
      rcases eq_or_lt_of_le (add_nonneg he hf) with h0 | h0
      · have e0 : e = 0 := by linarith
        refine ⟨(x1, x2, x3), ⟨0, ?_⟩, ⟨m, ?_⟩⟩
        · simp [e0]
        · dsimp only
          rw [← ha, ← hb, ← hc]
          linarith
      · set l := e / (e + f) with hl
        have hl0 : 0 ≤ l := div_nonneg he h0.le
        have hle : l * (e + f) = e := by rw [hl]; field_simp
        have hl1 : 0 ≤ 1 - l := by nlinarith
        refine ⟨(x1 - l * (a - m), x2 - l * (b - m), x3 - l * (c - m)), ⟨0, ?_⟩, ⟨m, ?_⟩⟩
        · dsimp only
          rw [show x1 - l * (a - m) - x1 - 0 = -(l * (a - m)) by ring,
            show x2 - l * (b - m) - x2 - 0 = -(l * (b - m)) by ring,
            show x3 - l * (c - m) - x3 - 0 = -(l * (c - m)) by ring,
            abs_neg, abs_neg, abs_neg, habs _ _ hl0, habs _ _ hl0, habs _ _ hl0]
          nlinarith
        · dsimp only
          rw [show x1 - l * (a - m) - y1 - m = (1 - l) * (a - m) by rw [ha]; ring,
            show x2 - l * (b - m) - y2 - m = (1 - l) * (b - m) by rw [hb]; ring,
            show x3 - l * (c - m) - y3 - m = (1 - l) * (c - m) by rw [hc]; ring,
            habs _ _ hl1, habs _ _ hl1, habs _ _ hl1]
          nlinarith
    obtain ⟨hab1, hab2⟩ := abs_le.mp hab
    obtain ⟨hac1, hac2⟩ := abs_le.mp hac
    obtain ⟨hbc1, hbc2⟩ := abs_le.mp hbc
    rcases le_total a b with o1 | o1 <;> rcases le_total b c with o2 | o2 <;>
      rcases le_total a c with o3 | o3 <;>
    first
    | (refine key a ?_
       rcases abs_cases (a - a) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
       rcases abs_cases (b - a) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
       rcases abs_cases (c - a) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith)
    | (refine key b ?_
       rcases abs_cases (a - b) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
       rcases abs_cases (b - b) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
       rcases abs_cases (c - b) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith)
    | (refine key c ?_
       rcases abs_cases (a - c) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
       rcases abs_cases (b - c) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
       rcases abs_cases (c - c) with ⟨h3, _⟩ | ⟨h3, _⟩ <;> linarith)


