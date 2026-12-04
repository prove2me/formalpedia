-- Prove2me | solution 1 for SigmoidWire.lemma_4_5_r0
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T23:39:33.586991+00:00
-- url     : https://prove2.me/submissions/4f1a420b-4dd1-4985-8424-50e9a9568448

import Mathlib

namespace SigmoidWireAux

open Finset

/-- Partial sums of the exponential series. -/
noncomputable def S (n : ℕ) (z : ℝ) : ℝ := ∑ j ∈ range n, z ^ j / (j.factorial : ℝ)

theorem S_succ (n : ℕ) (z : ℝ) : S (n + 1) z = S n z + z ^ n / (n.factorial : ℝ) := by
  simp only [S, sum_range_succ]

theorem S_zero_arg (n : ℕ) : S (n + 1) 0 = 1 := by
  induction n with
  | zero => simp [S]
  | succ n ih => rw [S_succ, ih]; simp

theorem hasDerivAt_term (n : ℕ) (z : ℝ) :
    HasDerivAt (fun z : ℝ => z ^ (n + 1) / ((n + 1).factorial : ℝ)) (z ^ n / (n.factorial : ℝ)) z := by
  have h := (hasDerivAt_pow (n + 1) z).div_const (((n + 1).factorial : ℕ) : ℝ)
  refine h.congr_deriv ?_
  have h1 : ((n.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel]
  rw [Nat.factorial_succ]
  push_cast
  field_simp

theorem hasDerivAt_S (n : ℕ) (z : ℝ) : HasDerivAt (S (n + 1)) (S n z) z := by
  induction n with
  | zero =>
    have h : S 1 = fun _ => (1 : ℝ) := by funext w; simp [S]
    rw [h]
    have h0 : S 0 z = 0 := by simp [S]
    rw [h0]
    exact hasDerivAt_const z 1
  | succ n ih =>
    have h : S (n + 1 + 1) = fun w => S (n + 1) w + w ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      funext w; exact S_succ (n + 1) w
    rw [h, S_succ n z]
    exact ih.add (hasDerivAt_term n z)

theorem nonneg_left (g g' : ℝ → ℝ) (hd : ∀ z, HasDerivAt g (g' z) z)
    (h : ∀ z, z ≤ 0 → g' z ≤ 0) (h0 : g 0 = 0) : ∀ z, z ≤ 0 → 0 ≤ g z := by
  intro z hz
  have hanti : AntitoneOn g (Set.Iic 0) :=
    antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd x).deriv]
        rw [interior_Iic] at hx
        exact h x (le_of_lt hx))
  have := hanti (Set.mem_Iic.mpr hz) (Set.mem_Iic.mpr le_rfl) hz
  rw [h0] at this
  exact this

theorem nonneg_right (g g' : ℝ → ℝ) (hd : ∀ z, HasDerivAt g (g' z) z)
    (h : ∀ z, 0 ≤ z → 0 ≤ g' z) (h0 : g 0 = 0) : ∀ z, 0 ≤ z → 0 ≤ g z := by
  intro z hz
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt).continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd x).deriv]
        rw [interior_Ici] at hx
        exact h x (le_of_lt hx))
  have := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz) hz
  rw [h0] at this
  exact this

/-- Sign of the remainder on the negative half-line. -/
theorem sign_left (n : ℕ) : ∀ z : ℝ, z ≤ 0 → 0 ≤ (-1) ^ n * (Real.exp z - S n z) := by
  induction n with
  | zero =>
    intro z _
    simp [S, (Real.exp_pos z).le]
  | succ n ih =>
    refine nonneg_left (fun z => (-1) ^ (n + 1) * (Real.exp z - S (n + 1) z))
      (fun z => (-1) ^ (n + 1) * (Real.exp z - S n z))
      (fun z => ((Real.hasDerivAt_exp z).sub (hasDerivAt_S n z)).const_mul _) ?_ ?_
    · intro z hz
      have := ih z hz
      rw [pow_succ]
      linarith
    · simp [S_zero_arg]

theorem abs_left (n : ℕ) (z : ℝ) (hz : z ≤ 0) :
    |Real.exp z - S n z| ≤ (-z) ^ n / (n.factorial : ℝ) := by
  have h1 := sign_left n z hz
  have h2 := sign_left (n + 1) z hz
  rw [S_succ, pow_succ] at h2
  have habs : |Real.exp z - S n z| = (-1) ^ n * (Real.exp z - S n z) := by
    rw [← abs_of_nonneg h1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs]
  have h3 : (-z) ^ n / (n.factorial : ℝ) = (-1) ^ n * (z ^ n / (n.factorial : ℝ)) := by
    rw [neg_pow]; ring
  rw [h3]
  linarith

theorem right_bound (n : ℕ) :
    ∀ w : ℝ, 0 ≤ w → 0 ≤ w ^ n / (n.factorial : ℝ) * Real.exp w - (Real.exp w - S n w) := by
  induction n with
  | zero =>
    intro w _
    simp [S]
  | succ n ih =>
    refine nonneg_right
      (fun w => w ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp w - (Real.exp w - S (n + 1) w))
      (fun w => (w ^ n / (n.factorial : ℝ) * Real.exp w +
        w ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp w) - (Real.exp w - S n w))
      (fun w => (((hasDerivAt_term n w).mul (Real.hasDerivAt_exp w))).sub
        ((Real.hasDerivAt_exp w).sub (hasDerivAt_S n w))) ?_ ?_
    · intro w hw
      have h1 := ih w hw
      have h2 : 0 ≤ w ^ (n + 1) / ((n + 1).factorial : ℝ) * Real.exp w := by positivity
      linarith
    · simp [S_zero_arg]

theorem abs_bound (k : ℕ) (a z : ℝ) (hz : |z| ≤ a) :
    |Real.exp z - S k z| ≤ Real.exp a * (a ^ k / (k.factorial : ℝ)) := by
  have ha : 0 ≤ a := (abs_nonneg z).trans hz
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  obtain ⟨hz1, hz2⟩ := abs_le.mp hz
  rcases le_total z 0 with h | h
  · calc |Real.exp z - S k z| ≤ (-z) ^ k / (k.factorial : ℝ) := abs_left k z h
      _ ≤ a ^ k / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) (by linarith) k) hfac.le
      _ ≤ Real.exp a * (a ^ k / (k.factorial : ℝ)) :=
          le_mul_of_one_le_left (by positivity) (Real.one_le_exp ha)
  · have h0 : 0 ≤ Real.exp z - S k z := by
      have := Real.sum_le_exp_of_nonneg h k
      simp only [S]; linarith
    rw [abs_of_nonneg h0]
    have h1 := right_bound k z h
    calc Real.exp z - S k z ≤ z ^ k / (k.factorial : ℝ) * Real.exp z := by linarith
      _ ≤ a ^ k / (k.factorial : ℝ) * Real.exp a :=
          mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ h hz2 k) hfac.le)
            (Real.exp_le_exp.mpr hz2) (Real.exp_pos z).le (by positivity)
      _ = Real.exp a * (a ^ k / (k.factorial : ℝ)) := mul_comm _ _

theorem pow_div_exp_le_factorial (k : ℕ) : ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have he : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  rw [div_le_iff₀ hfac, he] at h
  rw [div_pow, div_le_iff₀ (by positivity)]
  linarith

theorem S_pos_of_odd (k : ℕ) (hk : Odd k) (z : ℝ) : 0 < S k z := by
  rcases le_total z 0 with h | h
  · have h1 := sign_left k z h
    rw [hk.neg_one_pow] at h1
    linarith [Real.exp_pos z]
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := hk.pos; omega⟩
    have h1 : (1 : ℝ) ≤ S (m + 1) z := by
      have := single_le_sum (f := fun j => z ^ j / (j.factorial : ℝ)) (s := range (m + 1))
        (fun j _ => by positivity) (mem_range.mpr (Nat.succ_pos m))
      simpa [S] using this
    linarith

theorem S_mono (k : ℕ) (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : S k u ≤ S k v :=
  sum_le_sum fun j _ => div_le_div_of_nonneg_right (pow_le_pow_left₀ hu huv j) (by positivity)

theorem main (L : ℝ) (hL : 0 ≤ L) (k : ℕ) (hk : Odd k) (hkL : 10 * (L + 1) ≤ k) :
    (∀ y ∈ Set.Icc (-(L + 1)) (L + 1),
      |S k (-y) - Real.exp (-y)| ≤ Real.exp (L + 1) * ((L + 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k)) ∧
    Real.exp (L + 1) * ((L + 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k) ≤
      Real.exp (L + 1) * (Real.exp 1 / 10) ^ (10 * (L + 1)) ∧
    Real.exp (L + 1) * (Real.exp 1 / 10) ^ (10 * (L + 1)) ≤ Real.exp (-L + 1) ∧
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |1 / (1 + u) - 1 / (1 + v)| ≤ |u - v|) ∧
    (∀ y : ℝ, 0 < S k (-y)) ∧
    (∀ x : ℝ, x ≤ -(L + 1) →
      S k (-(-(L + 1))) ≤ S k (-x) ∧ Real.exp (L + 1) - Real.exp (-L + 1) ≤ S k (-(-(L + 1))) ∧
      1 / (1 + S k (-x)) ≤ Real.exp (-(L + 1)) ∧ Real.sigmoid x ≤ Real.exp (-(L + 1))) ∧
    ∀ x : ℝ, x ≤ L + 1 → |1 / (1 + S k (-x)) - Real.sigmoid x| ≤ Real.exp (-L + 1) := by
  have ha : 0 < L + 1 := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have he1 := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hke : 0 < ((k : ℝ) / Real.exp 1) ^ k := by positivity
  -- clause 1
  have c1 : ∀ y ∈ Set.Icc (-(L + 1)) (L + 1),
      |S k (-y) - Real.exp (-y)| ≤ Real.exp (L + 1) * ((L + 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k) := by
    intro y hy
    have hz : |(-y)| ≤ L + 1 := by rw [abs_neg, abs_le]; exact ⟨hy.1, hy.2⟩
    rw [abs_sub_comm]
    refine (abs_bound k (L + 1) (-y) hz).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    exact div_le_div_of_nonneg_left (by positivity) hke (pow_div_exp_le_factorial k)
  -- clause 2
  have hbase0 : 0 < Real.exp 1 / 10 := by positivity
  have hbase1 : Real.exp 1 / 10 ≤ 1 := by linarith
  have c2' : (L + 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k ≤ (Real.exp 1 / 10) ^ (10 * (L + 1)) := by
    have h1 : (L + 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k = ((L + 1) / ((k : ℝ) / Real.exp 1)) ^ k :=
      (div_pow _ _ _).symm
    have h2 : (L + 1) / ((k : ℝ) / Real.exp 1) ≤ Real.exp 1 / 10 := by
      rw [div_div_eq_mul_div, div_le_div_iff₀ hk0 (by norm_num)]
      nlinarith
    calc (L + 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k = ((L + 1) / ((k : ℝ) / Real.exp 1)) ^ k := h1
      _ ≤ (Real.exp 1 / 10) ^ k := pow_le_pow_left₀ (by positivity) h2 k
      _ = (Real.exp 1 / 10) ^ (k : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (Real.exp 1 / 10) ^ (10 * (L + 1)) :=
          Real.rpow_le_rpow_of_exponent_ge hbase0 hbase1 hkL
  have c2 : Real.exp (L + 1) * ((L + 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k) ≤
      Real.exp (L + 1) * (Real.exp 1 / 10) ^ (10 * (L + 1)) :=
    mul_le_mul_of_nonneg_left c2' (Real.exp_pos _).le
  -- clause 3
  have hbase2 : Real.exp 1 / 10 ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact (le_div_iff₀ he0).mpr (by nlinarith)
  have c3' : Real.exp (L + 1) * (Real.exp 1 / 10) ^ (10 * (L + 1)) ≤ Real.exp (-(9 * (L + 1))) := by
    have h1 : (Real.exp 1 / 10) ^ (10 * (L + 1)) ≤ Real.exp (-1) ^ (10 * (L + 1)) :=
      Real.rpow_le_rpow hbase0.le hbase2 (by linarith)
    have h2 : Real.exp (-1) ^ (10 * (L + 1)) = Real.exp (-1 * (10 * (L + 1))) :=
      (Real.exp_mul _ _).symm
    calc Real.exp (L + 1) * (Real.exp 1 / 10) ^ (10 * (L + 1))
        ≤ Real.exp (L + 1) * Real.exp (-1 * (10 * (L + 1))) := by
          rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-(9 * (L + 1))) := by rw [← Real.exp_add]; congr 1; ring
  have c3 : Real.exp (L + 1) * (Real.exp 1 / 10) ^ (10 * (L + 1)) ≤ Real.exp (-L + 1) :=
    c3'.trans (Real.exp_le_exp.mpr (by linarith))
  have c3one : Real.exp (L + 1) * (Real.exp 1 / 10) ^ (10 * (L + 1)) ≤ 1 :=
    c3'.trans (Real.exp_le_one_iff.mpr (by linarith))
  -- clause 4
  have c4 : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |1 / (1 + u) - 1 / (1 + v)| ≤ |u - v| := by
    intro u v hu hv
    have hpos : 0 < (1 + u) * (1 + v) := by positivity
    have h1 : 1 / (1 + u) - 1 / (1 + v) = (v - u) / ((1 + u) * (1 + v)) := by
      field_simp; ring
    rw [h1, abs_div, abs_of_pos hpos, div_le_iff₀ hpos, abs_sub_comm]
    exact le_mul_of_one_le_right (abs_nonneg _) (by nlinarith)
  -- clause 5
  have c5 : ∀ y : ℝ, 0 < S k (-y) := fun y => S_pos_of_odd k hk (-y)
  -- value at the left endpoint
  have hend : |S k (-(-(L + 1))) - Real.exp (-(-(L + 1)))| ≤
      Real.exp (L + 1) * ((L + 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k) :=
    c1 (-(L + 1)) ⟨le_rfl, by linarith⟩
  rw [neg_neg] at hend
  obtain ⟨hend1, -⟩ := abs_le.mp hend
  have hsig : ∀ x : ℝ, x ≤ -(L + 1) → Real.sigmoid x ≤ Real.exp (-(L + 1)) := by
    intro x hx
    rw [Real.sigmoid_def]
    calc (1 + Real.exp (-x))⁻¹ ≤ (Real.exp (-x))⁻¹ :=
          inv_anti₀ (Real.exp_pos _) (by linarith)
      _ = Real.exp x := by rw [← Real.exp_neg, neg_neg]
      _ ≤ Real.exp (-(L + 1)) := Real.exp_le_exp.mpr hx
  have c6 : ∀ x : ℝ, x ≤ -(L + 1) →
      S k (-(-(L + 1))) ≤ S k (-x) ∧ Real.exp (L + 1) - Real.exp (-L + 1) ≤ S k (-(-(L + 1))) ∧
      1 / (1 + S k (-x)) ≤ Real.exp (-(L + 1)) ∧ Real.sigmoid x ≤ Real.exp (-(L + 1)) := by
    intro x hx
    have hm : S k (-(-(L + 1))) ≤ S k (-x) := by
      rw [neg_neg]; exact S_mono k _ _ ha.le (by linarith)
    refine ⟨hm, ?_, ?_, hsig x hx⟩
    · rw [neg_neg]; linarith
    · rw [neg_neg] at hm
      have h1 : Real.exp (L + 1) ≤ 1 + S k (-x) := by linarith
      calc 1 / (1 + S k (-x)) ≤ 1 / Real.exp (L + 1) :=
            one_div_le_one_div_of_le (Real.exp_pos _) h1
        _ = Real.exp (-(L + 1)) := by rw [Real.exp_neg, one_div]
  refine ⟨c1, c2, c3, c4, c5, c6, ?_⟩
  intro x hx
  by_cases hxl : -(L + 1) ≤ x
  · rw [Real.sigmoid_def, ← one_div]
    calc |1 / (1 + S k (-x)) - 1 / (1 + Real.exp (-x))| ≤ |S k (-x) - Real.exp (-x)| :=
          c4 _ _ (c5 x).le (Real.exp_pos _).le
      _ ≤ Real.exp (L + 1) * ((L + 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k) := c1 x ⟨hxl, hx⟩
      _ ≤ Real.exp (-L + 1) := c2.trans c3
  · push Not at hxl
    obtain ⟨-, -, h3, h4⟩ := c6 x hxl.le
    have h5 : 0 < 1 / (1 + S k (-x)) := by have := c5 x; positivity
    have h6 := Real.sigmoid_pos x
    have h7 : Real.exp (-(L + 1)) ≤ Real.exp (-L + 1) := Real.exp_le_exp.mpr (by linarith)
    rw [abs_le]
    constructor <;> linarith

end SigmoidWireAux

theorem solution (L : ℝ) (hL : 0 ≤ L) (k : ℕ) (hk : Odd k) (hkL : 10 * (L + 1) ≤ k) :
    let T : ℝ → ℝ := fun y => ∑ j ∈ Finset.range k, (-y) ^ j / (j.factorial : ℝ)
    (∀ y ∈ Set.Icc (-(L + 1)) (L + 1),
      |T y - Real.exp (-y)| ≤ Real.exp (L + 1) * ((L + 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k)) ∧
    Real.exp (L + 1) * ((L + 1) ^ k / ((k : ℝ) / Real.exp 1) ^ k) ≤
      Real.exp (L + 1) * (Real.exp 1 / 10) ^ (10 * (L + 1)) ∧
    Real.exp (L + 1) * (Real.exp 1 / 10) ^ (10 * (L + 1)) ≤ Real.exp (-L + 1) ∧
    (∀ u v : ℝ, 0 ≤ u → 0 ≤ v → |1 / (1 + u) - 1 / (1 + v)| ≤ |u - v|) ∧
    (∀ y : ℝ, 0 < T y) ∧
    (∀ x : ℝ, x ≤ -(L + 1) →
      T (-(L + 1)) ≤ T x ∧ Real.exp (L + 1) - Real.exp (-L + 1) ≤ T (-(L + 1)) ∧
      1 / (1 + T x) ≤ Real.exp (-(L + 1)) ∧ Real.sigmoid x ≤ Real.exp (-(L + 1))) ∧
    ∀ x : ℝ, x ≤ L + 1 → |1 / (1 + T x) - Real.sigmoid x| ≤ Real.exp (-L + 1) := by
  intro T
  exact SigmoidWireAux.main L hL k hk hkL
