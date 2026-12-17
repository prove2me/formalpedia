-- Prove2me | solution 1 for MounirSy.MainMajorityRecurrence
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:30:19.172509+00:00
-- url     : https://prove2.me/submissions/461c88d4-99d5-47c9-90c0-1fb4381d3812

-- Mounir Sy directed this work with OpenAI Codex.
-- https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/004-majority-arrays/MajorityArrays.lean
import Definitions.hex_0e.hex_51.Def_MounirSy_MajorityRecurrence

/-!
# Three-column binary arrays without a strict local majority
Mounir Sy. OEIS A183304.

An array consists of n ordered triples of bits. A cell passes if at most half
of its existing orthogonal neighbors have its value. All counts below use
this test, including the top, bottom, and single-row cases.
-/

namespace MajorityArrays
noncomputable section
open scoped Classical




















def prepend {k : ℕ} (v : Row) (f : Grid k) : Grid (k+1) :=
  Fin.cons v f

theorem splitSum {k : ℕ} (F : Grid (k+1) → ℕ) :
    (∑ g, F g) = ∑ v : Row, ∑ f : Grid k, F (prepend v f) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => Row)) F,
      Fintype.sum_prod_type]
  rfl

theorem above_succ {k : ℕ} (pre : Option Row) (v : Row) (f : Grid k) (i : Fin k) :
    above pre (prepend v f) i.succ = above (some v) f i := by
  unfold above
  rw [if_pos (by simp : 0 < i.succ.val)]
  split
  · next h =>
      have e : (⟨i.succ.val - 1, by omega⟩ : Fin (k+1)) =
          (⟨i.val - 1, by omega⟩ : Fin k).succ := by ext; simp; omega
      rw [e, prepend, Fin.cons_succ]
  · next h =>
      have e : (⟨i.succ.val - 1, by omega⟩ : Fin (k+1)) = 0 := by ext; simp; omega
      rw [e, prepend, Fin.cons_zero]

theorem below_succ {k : ℕ} (v : Row) (f : Grid k) (i : Fin k) :
    below (prepend v f) i.succ = below f i := by
  unfold below
  by_cases h : i.val + 1 < k
  · rw [dif_pos (by simpa using h : i.succ.val + 1 < k + 1), dif_pos h]
    change some (prepend v f (⟨i.val + 1, h⟩ : Fin k).succ) = _
    rw [prepend, Fin.cons_succ]
  · rw [dif_neg (by simpa using h : ¬ i.succ.val + 1 < k + 1), dif_neg h]

theorem firstRow {k : ℕ} (pre : Option Row) (v w : Row) (f : Grid k) :
    ValidFrom pre (prepend v (prepend w f)) ↔
    legal pre v (some w) = true ∧ ValidFrom (some v) (prepend w f) := by
  unfold ValidFrom
  rw [Fin.forall_fin_succ]
  apply and_congr
  · have hb : below (prepend v (prepend w f)) 0 = some w := by
      rw [below, dif_pos (by simp)]
      change some (prepend v (prepend w f) (0 : Fin (k+1)).succ) = _
      simp [prepend]
    rw [hb]
    simp [above, prepend]
  · apply forall_congr'
    intro i
    rw [above_succ, below_succ]
    simp only [prepend, Fin.cons_succ]

def completions (k : ℕ) (pre : Option Row) (v : Row) : ℕ :=
  ∑ f : Grid k, if ValidFrom pre (prepend v f) then 1 else 0

theorem raw_split (k : ℕ) : rawCount (k+1) = ∑ v, completions k none v := by
  rw [rawCount, Finset.card_filter, splitSum]
  rfl

theorem bottom (pre : Option Row) (v : Row) :
    completions 0 pre v = if legal pre v none then 1 else 0 := by
  rw [completions, Fintype.sum_unique]
  simp [ValidFrom, Fin.forall_fin_succ, above, below, prepend]

theorem nextRow (k : ℕ) (pre : Option Row) (v : Row) :
    completions (k+1) pre v =
    ∑ w, if legal pre v (some w) then completions k (some v) w else 0 := by
  rw [completions, splitSum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : legal pre v (some w) = true <;> simp [firstRow, h, completions]

/- A table entry counts the ways to finish below a specified pair of rows.
   The fourth coordinate handles constant upper rows. -/
structure State where
  p : ℕ
  r : ℕ
  t : ℕ
  z : ℕ

def seed : State := ⟨1, 0, 1, 1⟩

def step (x : State) : State :=
  ⟨x.r + x.t, x.p + x.r, 2*x.r + x.t, x.p + 2*x.r⟩

def state : ℕ → State
  | 0 => seed
  | k+1 => step (state k)

def readout (x : State) : ℕ := 3*x.p + 5*x.r + x.t

def code (v : Row) : ℕ := 4*v.1.toNat + 2*v.2.1.toNat + v.2.2.toNat

def weight (x : State) (u v : Row) : ℕ :=
  match code u, code v with
  | 0, 2 | 2, 2 | 5, 5 | 7, 5 => x.p
  | 0, 3 | 0, 6 | 7, 1 | 7, 4 => x.z
  | 0, 5 | 2, 5 | 5, 2 | 7, 2 => x.r + x.t
  | 1, 2 | 1, 5 | 3, 2 | 3, 5 | 4, 2 | 4, 5 | 6, 2 | 6, 5 => x.t
  | 1, 4 | 2, 3 | 2, 6 | 3, 6 | 4, 1 | 5, 1 | 5, 4 | 6, 3 => x.r
  | 1, 6 | 3, 4 | 4, 3 | 6, 1 => x.p + x.r
  | _, _ => 0

theorem rowSum (f : Row → ℕ) :
    (∑ v, f v) =
      f (false, false, false) +
      f (false, false, true) +
      f (false, true, false) +
      f (false, true, true) +
      f (true, false, false) +
      f (true, false, true) +
      f (true, true, false) +
      f (true, true, true) := by
  simp only [Row, Fintype.sum_prod_type, Fintype.sum_bool]
  ac_rfl

set_option maxHeartbeats 4000000 in
theorem table_bottom (u v : Row) :
    (if legal (some u) v none then 1 else 0) = weight seed u v := by
  rcases u with ⟨_ | _, _ | _, _ | _⟩ <;>
    rcases v with ⟨_ | _, _ | _, _ | _⟩ <;> rfl

set_option maxHeartbeats 8000000 in
theorem table_step (x : State) (u v : Row) :
    (∑ w, if legal (some u) v (some w) then weight x v w else 0) =
    weight (step x) u v := by
  rw [rowSum]
  rcases u with ⟨_ | _, _ | _, _ | _⟩ <;>
    rcases v with ⟨_ | _, _ | _, _ | _⟩ <;>
    simp [legal, passes, vertical, weight, code, step] <;> ring

theorem table_correct (k : ℕ) (u v : Row) :
    completions k (some u) v = weight (state k) u v := by
  induction k generalizing u v with
  | zero => rw [bottom, state, table_bottom]
  | succ k ih =>
    rw [nextRow, state, ← table_step]
    simp only [ih]

set_option maxHeartbeats 4000000 in
theorem table_top (x : State) :
    (∑ u, ∑ v, if legal none u (some v) then weight x u v else 0) =
      2 * readout x := by
  simp only [rowSum]
  simp [legal, passes, vertical, weight, code, readout]
  ring

theorem one_row : rawCount 1 = 2 := by
  rw [raw_split, rowSum]
  simp only [bottom]
  rfl

theorem raw_formula (k : ℕ) : rawCount (k+2) = 2 * readout (state k) := by
  rw [raw_split, ← table_top]
  simp only [nextRow, table_correct]

theorem exact_half (n : ℕ) : rawCount (n+1) = 2 * a (n+1) := by
  unfold a
  cases n with
  | zero => rw [one_row]
  | succ k => rw [raw_formula]; omega

theorem a_zero : a 0 = 0 := by
  rw [a, rawCount, Finset.card_filter, Fintype.sum_unique]
  split <;> rfl

theorem a_one : a 1 = 1 := by rw [a, one_row]

theorem formula (k : ℕ) : a (k+2) = readout (state k) := by
  rw [a, raw_formula]
  omega

theorem a_two : a 2 = 4 := by rw [formula]; rfl
theorem a_three : a 3 = 9 := by rw [formula]; rfl

theorem cubic (x : State) :
    readout (step (step (step x))) = 2 * readout (step (step x)) + readout x := by
  simp only [readout, step]
  ring

theorem recurrence (k : ℕ) : a (k+4) = 2 * a (k+3) + a (k+1) := by
  cases k with
  | zero => rw [formula, a_three, a_one]; rfl
  | succ n =>
    rw [formula, formula, formula, state, state, state]
    exact cubic (state n)

/- The comparison sequence and its first differences, OEIS A052980 and A214260. -/




theorem base_rec (n : ℕ) : base (n+3) = 2 * base (n+2) + base n := by
  rw [base]

theorem base_mono (n : ℕ) : base n ≤ base (n+1) := by
  match n with
  | 0 => decide
  | 1 => decide
  | n+2 => rw [base_rec n]; omega

theorem two_apart (n : ℕ) : a (n+1) + base n = base (n+2) := by
  match n with
  | 0 => rw [a_one]; rfl
  | 1 => rw [a_two]; rfl
  | 2 => rw [a_three]; rfl
  | k+3 =>
    have h₀ := two_apart k
    have h₂ := two_apart (k+2)
    rw [recurrence, base_rec k, base_rec (k+2)]
    simp only [Nat.add_assoc, Nat.reduceAdd] at h₂ ⊢
    omega

theorem first_differences (n : ℕ) : a (n+1) = diff n + diff (n+1) := by
  have := two_apart n
  have h := base_mono n
  have h' := base_mono (n+1)
  unfold diff
  simp only [Nat.add_assoc, Nat.reduceAdd] at h' ⊢
  omega

open PowerSeries



theorem denominator (f : PowerSeries ℤ) :
    (1 - 2*X - X^3) * f = f - X*f - X*f - X*(X*(X*f)) := by ring

theorem generating_function :
    (1 - 2*X - X^3) * series a = X * (1+X)^2 := by
  rw [denominator, show (X : PowerSeries ℤ) * (1+X)^2 =
    X + X*X + X*X + X*(X*X) by ring]
  apply PowerSeries.ext
  intro n
  match n with
  | 0 | 1 | 2 | 3 =>
    norm_num [map_sub, map_add, coeff_succ_X_mul, coeff_zero_X_mul, coeff_X,
      series, a_zero, a_one, a_two, a_three]
  | k+4 =>
    simp only [map_sub, map_add, coeff_succ_X_mul, coeff_X, series, coeff_mk]
    simp [recurrence]
    ring

theorem base_gf :
    (1 - 2*X - X^3) * series base = 1 - X := by
  rw [denominator]
  apply PowerSeries.ext
  intro n
  match n with
  | 0 | 1 | 2 =>
    norm_num [map_sub, coeff_succ_X_mul, coeff_zero_X_mul, coeff_X, coeff_one,
      series, base]
  | k+3 =>
    simp only [map_sub, coeff_succ_X_mul, coeff_X, coeff_one, series, coeff_mk]
    simp [base_rec]
    ring

/- A sliding determinant witnesses the minimal eventual recurrence order. -/
section
variable {K : Type*} [CommRing K]

def minor3 (a b c d e f g h i : K) : K :=
  a*(e*i - f*h) - b*(d*i - f*g) + c*(d*h - e*g)

def hankel (K : Type*) [CommRing K] (k : ℕ) : K :=
  minor3 (a (k+1) : K) (a (k+2)) (a (k+3))
         (a (k+2)) (a (k+3)) (a (k+4))
         (a (k+3)) (a (k+4)) (a (k+5))

theorem hankel_value (k : ℕ) : hankel K k = -16 := by
  induction k with
  | zero =>
    have h₄ : a 4 = 19 := by rw [recurrence, a_three, a_one]
    have h₅ : a 5 = 42 := by rw [recurrence, h₄, a_two]
    norm_num [hankel, minor3, a_one, a_two, a_three, h₄, h₅]
  | succ k ih =>
    rw [← ih]
    unfold hankel minor3
    simp only [Nat.add_assoc, Nat.reduceAdd]
    rw [recurrence (k+2), recurrence (k+1), recurrence k]
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring

theorem minimal [CharZero K] (s t : K) (N : ℕ) :
    ¬ ∀ n ≥ N, (a (n+2) : K) = s * a (n+1) + t * a n := by
  intro h
  have h₁ := h (N+1) (by omega)
  have h₂ := h (N+2) (by omega)
  have h₃ := h (N+3) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h₁ h₂ h₃
  have hz : hankel K N = 0 := by
    unfold hankel
    conv_lhs =>
      arg 3
      rw [h₁]
    conv_lhs =>
      arg 6
      rw [h₂]
    conv_lhs =>
      arg 9
      rw [h₃]
    unfold minor3
    ring
  rw [hankel_value] at hz
  norm_num at hz

end
/-- All three empirical entries in OEIS A183304, with exact division and
    the series for the sequence whose differences define A214260. -/
theorem main :
    (∀ n, rawCount (n+1) = 2 * a (n+1)) ∧
    (a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 9) ∧
    (∀ k, a (k+4) = 2 * a (k+3) + a (k+1)) ∧
    ((1 - 2*X - X^3) * series a = X * (1+X)^2) ∧
    ((1 - 2*X - X^3) * series base = 1 - X) ∧
    (∀ n, a (n+1) = diff n + diff (n+1)) :=
  ⟨exact_half, ⟨a_zero, a_one, a_two, a_three⟩, recurrence,
    generating_function, base_gf, first_differences⟩

/- Axiom audit of every named theorem and data definition above. -/

end
end MajorityArrays

open PowerSeries MajorityArrays

theorem solution :
    (∀ n, rawCount (n+1) = 2 * a (n+1)) ∧
    (a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 4 ∧ a 3 = 9) ∧
    (∀ k, a (k+4) = 2 * a (k+3) + a (k+1)) ∧
    ((1 - 2*X - X^3) * series a = X * (1+X)^2) ∧
    ((1 - 2*X - X^3) * series base = 1 - X) ∧
    (∀ n, a (n+1) = diff n + diff (n+1)) := MajorityArrays.main
