-- Prove2me | solution 1 for OrthogonalPairLaw.parity_bias_and_total_variation
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-02T14:48:20.05649+00:00
-- url     : https://prove2.me/submissions/e8a1d6ae-5070-4fdc-bc27-d150c677f539

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

private abbrev B := Bool × Bool
private abbrev V (m : ℕ) := Fin m → B
private def e (x : B) : ℚ := if x.1 && x.2 then -1 else 1
private def l (u x : B) : ℚ := if (u.1 && x.1) ^^ (u.2 && x.2) then -1 else 1
private def phase {m : ℕ} (x : V m) : ℚ := ∏ i, e (x i)
private def character {m : ℕ} (u x : V m) : ℚ := ∏ i, l (u i) (x i)
private def q (m : ℕ) := (2 : ℚ)^m
private def mass {m : ℕ} (x : V m) : ℚ :=
  if phase x = 1 then 2 / (q m * (q m + 1)) else 0

private theorem localTwist (u : B) : (∑ x : B, e x * l u x) = 2 * e u := by
  obtain ⟨a,b⟩ := u; cases a <;> cases b <;> decide +kernel
private theorem localLinear (u : B) (h : u ≠ (false,false)) : (∑ x : B, l u x) = 0 := by
  obtain ⟨a,b⟩ := u; cases a <;> cases b <;> first | contradiction | decide +kernel
private theorem signs {m : ℕ} (x : V m) : phase x = 1 ∨ phase x = -1 := by
  have one : ∀ b : B, e b * e b = 1 := by decide +kernel
  have sq : phase x * phase x = 1 := by simp [phase, ← Finset.prod_mul_distrib, one]
  have z : (phase x - 1) * (phase x + 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp z with h | h
  · left; linarith
  · right; linarith
private theorem phaseSum (m : ℕ) : (∑ x : V m, phase x) = q m := by
  have one : (∑ x : B, e x) = 2 := by decide +kernel
  simp only [phase, ← Fintype.prod_sum, one]; simp [q]
private theorem charSum {m : ℕ} (u : V m) (h : u ≠ fun _ => (false,false)) :
    (∑ x : V m, character u x) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ (false,false) := by
    by_contra! h'; exact h (funext h')
  simp only [character, ← Fintype.prod_sum]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (localLinear (u i) hi)
private theorem twist {m : ℕ} (u : V m) :
    (∑ x : V m, phase x * character u x) = q m * phase u := by
  simp only [phase, character, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : Fin m) (z : B) => e z * l (u i) z)]
  simp only [localTwist, Finset.prod_mul_distrib]
  simp [q]
private theorem massFormula {m : ℕ} (x : V m) :
    mass x = (1 + phase x) / (q m * (q m + 1)) := by
  rcases signs x with h | h <;> norm_num [mass,h]

private theorem sumQuot {ι : Type} [Fintype ι] (f : ι → ℚ) (d : ℚ) :
    (∑ i, f i / d) = (∑ i, f i) / d := by simp only [div_eq_mul_inv, Finset.sum_mul]

theorem solution (m : ℕ) :
    let X := Fin m → Bool × Bool
    let F := fun x : X => ∏ i, (if (x i).1 && (x i).2 then (-1 : ℚ) else 1)
    let χ := fun u x : X => ∏ i,
      (if ((u i).1 && (x i).1) ^^ ((u i).2 && (x i).2) then (-1 : ℚ) else 1)
    let Q := (2 : ℚ)^m
    let P := fun x : X => if F x = 1 then 2 / (Q * (Q + 1)) else 0
    (∑ x : X, P x) = 1 ∧
    (∀ u : X, u ≠ (fun _ => (false,false)) →
      |∑ x : X, P x * χ u x| = 1 / (Q + 1)) ∧
    (∑ x : X, |P x - 1 / Q^2|) / 2 = (Q - 1) / (2 * Q) := by
  change (∑ x : V m, mass x) = 1 ∧
    (∀ u : V m, u ≠ _ → |∑ x : V m, mass x * character u x| = 1 / (q m + 1)) ∧
    (∑ x : V m, |mass x - 1 / (q m)^2|) / 2 = (q m - 1) / (2 * q m)
  have hq : 0 < q m := by unfold q; positivity
  have h1 : 1 ≤ q m := one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)
  have hd : q m + 1 ≠ 0 := by linarith
  have card : (Fintype.card (V m) : ℚ) = (q m)^2 := by
    norm_num [V, B, q, Fintype.card_prod, pow_two, ← mul_pow]
  have ones : (∑ _x : V m, (1 : ℚ)) = (q m)^2 := by simpa using card
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [massFormula]; rw [sumQuot, Finset.sum_add_distrib, ones, phaseSum]
    field_simp [hq.ne',hd]
  · intro u hu
    have rearr (x : V m) : mass x * character u x =
        (character u x + phase x * character u x) / (q m * (q m + 1)) := by
      rw [massFormula]; ring
    simp_rw [rearr]; rw [sumQuot, Finset.sum_add_distrib, charSum u hu, twist, zero_add]
    have eq : q m * phase u / (q m * (q m + 1)) = phase u / (q m + 1) := by
      field_simp [hq.ne',hd]
    rw [eq,abs_div,abs_of_pos (show 0 < q m + 1 by linarith)]
    rcases signs u with h | h <;> norm_num [h]
  · have term (x : V m) : |mass x - 1 / (q m)^2| =
        (q m - phase x) / ((q m)^2 * (q m + 1)) := by
      rcases signs x with h | h
      · have diff : mass x - 1 / (q m)^2 = (q m - 1) / ((q m)^2 * (q m + 1)) := by
          rw [massFormula,h]; field_simp [hq.ne',hd]; ring
        rw [diff,h,abs_of_nonneg (div_nonneg (sub_nonneg.mpr h1) (by positivity))]
      · norm_num [mass,h,abs_div,abs_of_pos (sq_pos_of_pos hq)]; field_simp [hq.ne',hd]
    simp_rw [term]; rw [sumQuot,Finset.sum_sub_distrib,phaseSum]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card]
    field_simp [hq.ne',hd]; ring
