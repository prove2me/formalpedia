-- Prove2me | solution 1 for RamanujanLostNotebook.PartIV.entry_7_3_1_a
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T03:33:04.252986+00:00
-- url     : https://prove2.me/submissions/9d856ebd-c49a-4e9e-a46e-61176279ca78

import Mathlib

-- Normalized moments for the diagonal Padé approximants of exp (2s / b).
private noncomputable def weight (b s : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (1 - x ^ 2) ^ n * Real.exp ((x + 1) * s / b) /
    ((2 * b) ^ n * n.factorial * b)

private lemma weight_step {b : ℝ} (hb : 0 < b) (s : ℝ) (n : ℕ) (x : ℝ) :
    (1 - x ^ 2) * weight b s n x =
      2 * (n + 1 : ℝ) * b * weight b s (n + 1) x := by
  unfold weight
  rw [Nat.factorial_succ, pow_succ, pow_succ (2 * b)]
  push_cast
  field_simp
  ring

private lemma weight_deriv {b : ℝ} (hb : 0 < b) (s : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (weight b s (n + 1))
      ((s * weight b s (n + 1) x - x * weight b s n x) / b) x := by
  have he := ((((hasDerivAt_id' x).add_const 1).mul_const s).div_const b).exp
  have hp := ((hasDerivAt_id' x).pow 2).const_sub (1 : ℝ)
  refine ((((hp.pow (n + 1)).mul he).div_const
    ((2 * b) ^ (n + 1) * ((n + 1).factorial : ℝ) * b))).congr_deriv ?_
  simp only [weight, Pi.pow_apply, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    pow_succ (2 * b) n, pow_succ (1 - x ^ 2) n]
  field_simp
  ring

-- Differentiating b (x w_n + s w_{n+1}) cancels the mixed terms.
private lemma primitive_deriv {b s : ℝ} (hb : 0 < b) (hs : s ^ 2 = 1)
    (n : ℕ) (x y : ℝ)
    (h : HasDerivAt (weight b s n) ((s * weight b s n x - y) / b) x) :
    HasDerivAt (fun t => b * (t * weight b s n t + s * weight b s (n + 1) t))
      (b * weight b s n x + weight b s (n + 1) x - x * y) x := by
  refine ((((hasDerivAt_id' x).mul h).add
    ((weight_deriv hb s n x).const_mul s)).const_mul b).congr_deriv ?_
  field_simp
  linear_combination weight b s (n + 1) x * hs

private lemma moments {b s : ℝ} (hb : 0 < b) (hs : s ^ 2 = 1) :
    ∃ I : ℕ → ℝ, (∀ n, 0 ≤ I n) ∧
      s * I 0 = Real.exp (2 * s / b) - 1 ∧
      b * I 0 + I 1 = Real.exp (2 * s / b) + 1 ∧
      ∀ n : ℕ, (2 * n + 3 : ℝ) * b * I (n + 1) + I (n + 2) = I n := by
  let w := weight b s
  have hi (n : ℕ) : IntervalIntegrable (w n) MeasureTheory.volume (-1) 1 :=
    (show Continuous (w n) by unfold w weight; fun_prop).intervalIntegrable _ _
  have he (x : ℝ) := ((((hasDerivAt_id' x).add_const 1).mul_const s).div_const b).exp
  have hd (x : ℝ) : HasDerivAt (w 0) ((s * w 0 x - 0) / b) x := by
    unfold w weight
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    refine ((he x).div_const b).congr_deriv ?_
    ring
  refine ⟨fun n => ∫ x in (-1 : ℝ)..1, w n x, ?_, ?_, ?_, ?_⟩
  · intro n
    apply intervalIntegral.integral_nonneg (by norm_num)
    rintro x ⟨hl, hr⟩
    have hx : 0 ≤ 1 - x ^ 2 := by nlinarith
    unfold w weight
    positivity
  · rw [← intervalIntegral.integral_const_mul]
    have h (x : ℝ) : HasDerivAt (fun t => Real.exp ((t + 1) * s / b)) (s * w 0 x) x := by
      refine (he x).congr_deriv ?_
      simp only [w, weight, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x) ((hi 0).const_mul s)]
    norm_num
  · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      ((hi 0).const_mul b) (hi 1)]
    have h (x : ℝ) := primitive_deriv hb hs 0 x 0 (hd x)
    simp only [mul_zero, sub_zero] at h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      (((hi 0).const_mul b).add (hi 1))]
    norm_num [weight, hb.ne']
    field_simp
  · intro n
    rw [← sub_eq_zero, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hi (n + 1)).const_mul _) (hi (n + 2)),
      ← intervalIntegral.integral_sub
        (((hi (n + 1)).const_mul _).add (hi (n + 2))) (hi n)]
    have h (x : ℝ) : HasDerivAt
        (fun t => b * (t * w (n + 1) t + s * w (n + 2) t))
        ((2 * n + 3 : ℝ) * b * w (n + 1) x + w (n + 2) x - w n x) x := by
      refine (primitive_deriv hb hs (n + 1) x (x * w n x)
        (weight_deriv hb s n x)).congr_deriv ?_
      unfold w
      linear_combination weight_step hb s n x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h x)
      ((((hi (n + 1)).const_mul _).add (hi (n + 2))).sub (hi n))]
    norm_num [w, weight]

-- Both columns of the convergents have the same recurrence.
private def continuant (b d : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => d
  | n + 2 => (2 * n + 3) * b * continuant b d (n + 1) + continuant b d n

private lemma continuant_step (b d n : ℕ) :
    (continuant b d (n + 2) : ℝ) =
      (2 * n + 3 : ℝ) * b * continuant b d (n + 1) + continuant b d n := by
  rw [continuant]
  push_cast
  rfl

private lemma approximation {b d p : ℕ} (hb : 0 < b) {s : ℝ} (hs : s ^ 2 = 1)
    (hd : (d : ℝ) = b - s) (hp : (p : ℝ) = b + s)
    (n : ℕ) (hn : (-1 : ℝ) ^ n * s = 1) :
    let err := (continuant b d n : ℝ) * Real.exp (2 * s / b) - continuant b p n
    0 ≤ err ∧ (b : ℝ) * continuant b d n * n * err ≤ 1 := by
  obtain ⟨I, hI, h0, h1, recI⟩ := moments (by exact_mod_cast hb : (0 : ℝ) < b) hs
  have err_eq (k : ℕ) :
      (continuant b d k : ℝ) * Real.exp (2 * s / b) - continuant b p k =
        (-1 : ℝ) ^ k * s * I k := by
    induction k using Nat.twoStepInduction with
    | zero =>
      simp only [continuant, Nat.cast_one, pow_zero, one_mul]
      exact h0.symm
    | one =>
      simp only [continuant, hd, hp, pow_one]
      linear_combination s * h1 - (b : ℝ) * h0
    | more k ih ih' =>
      rw [continuant_step, continuant_step]
      linear_combination (2 * (k : ℝ) + 3) * b * ih' + ih - (-1 : ℝ) ^ k * s * recI k
  -- The determinant identity bounds each error without estimating an integral.
  have det (k : ℕ) :
      (continuant b d (k + 1) : ℝ) * I k + continuant b d k * I (k + 1) = 2 := by
    induction k with
    | zero =>
      simp only [continuant, Nat.cast_one, hd]
      linear_combination h1 - h0
    | succ k ih =>
      rw [continuant_step b d k]
      linear_combination ih + (continuant b d (k + 1) : ℝ) * recI k
  dsimp only
  rw [err_eq, hn, one_mul]
  refine ⟨hI n, ?_⟩
  cases n with
  | zero => simp
  | succ k =>
    have h := det (k + 1)
    rw [continuant_step] at h
    have hpos (i j : ℕ) : 0 ≤ (continuant b d i : ℝ) * I j :=
      mul_nonneg (by positivity) (hI j)
    rw [Nat.cast_succ]
    linarith only [h, hpos k (k + 1), hpos (k + 1) (k + 2),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (hpos (k + 1) (k + 1))]

private lemma continuant_bounds {b d : ℕ} (hb : 0 < b) (hd : d ≤ b + 1)
    (n : ℕ) (hn : 3 ≤ n) :
    n ≤ continuant b d n ∧ continuant b d n ≤ (2 * b * n) ^ n := by
  constructor
  · -- The first denominator can vanish when b = s = 1.
    have hpos (k : ℕ) : 0 < continuant b d (k + 2) := by
      induction k with
      | zero => simp [continuant]
      | succ k ih =>
        rw [continuant]
        exact Nat.add_pos_left (Nat.mul_pos (by positivity) ih) _
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 3 = (k + 1) + 2 by rfl, continuant]
    calc
      k + 1 + 2 ≤ 2 * (k + 1) + 3 := by omega
      _ ≤ (2 * (k + 1) + 3) * b := Nat.le_mul_of_pos_right _ hb
      _ ≤ (2 * (k + 1) + 3) * b * continuant b d (k + 2) :=
        Nat.le_mul_of_pos_right _ (hpos k)
      _ ≤ _ := Nat.le_add_right _ _
  · let R := 2 * b * n
    have hR : 0 < R := by unfold R; positivity
    suffices h : ∀ k ≤ n, continuant b d k ≤ R ^ k from h n le_rfl
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp [continuant]
    | one =>
      intro _
      rw [continuant, pow_one]
      exact (show d ≤ 2 * b by omega).trans (Nat.le_mul_of_pos_right _ (by omega : 0 < n))
    | more k ih ih' =>
      intro hk
      have hc : (2 * k + 3) * b + 1 ≤ R := calc
        _ ≤ (2 * k + 3) * b + b := by omega
        _ = 2 * b * (k + 2) := by ring
        _ ≤ R := Nat.mul_le_mul_left _ hk
      rw [continuant]
      calc
        _ ≤ (2 * k + 3) * b * R ^ (k + 1) + R ^ (k + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (ih' (by omega)))
            ((ih (by omega)).trans (Nat.pow_le_pow_right hR (Nat.le_succ k)))
        _ = ((2 * k + 3) * b + 1) * R ^ (k + 1) := by ring
        _ ≤ R * R ^ (k + 1) := Nat.mul_le_mul_right _ hc
        _ = R ^ (k + 2) := (pow_succ' R _).symm

-- A linear lower bound on q suffices: only when log q ≥ n do we
-- need to use the upper estimate q ≤ (C n)^n.
private lemma log_bound {n : ℕ} {q C ε : ℝ} (hε : 0 < ε) (hC : 0 < C)
    (hlarge : Real.exp (Real.exp 1) < n) (hc : Real.exp (Real.log C / ε) < n)
    (hlo : (n : ℝ) ≤ q) (hhi : q ≤ (C * n) ^ n) :
    Real.log q < n * ((1 + ε) * Real.log (Real.log q)) := by
  have hn : (0 : ℝ) < n := (Real.exp_pos _).trans hlarge
  have hq := hn.trans_le hlo
  rcases le_total (Real.log q) (n : ℝ) with h | h
  · have hl := (Real.lt_log_iff_exp_lt hq).mpr (hlarge.trans_le hlo)
    have hll : 1 < Real.log (Real.log q) :=
      (Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hl)).mpr hl
    exact h.trans_lt (lt_mul_of_one_lt_right hn (by nlinarith))
  · have hc' := (div_lt_iff₀ hε).mp ((Real.lt_log_iff_exp_lt hn).mpr hc)
    calc
      Real.log q ≤ Real.log ((C * n) ^ n) := Real.log_le_log hq hhi
      _ = n * (Real.log C + Real.log n) := by
        rw [Real.log_pow, Real.log_mul hC.ne' hn.ne']
      _ < n * ((1 + ε) * Real.log n) :=
        mul_lt_mul_of_pos_left (by linarith only [hc']) hn
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.log_le_log hn h) (by positivity)) hn.le

private lemma large_index {s : ℝ} (hs : s ^ 2 = 1) (X : ℝ) :
    ∃ n : ℕ, X < n ∧ (-1 : ℝ) ^ n * s = 1 := by
  obtain ⟨m, hm⟩ := exists_nat_gt X
  have h : ((-1 : ℝ) ^ m * s) ^ 2 = 1 := by
    rw [mul_pow, hs, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rcases sq_eq_one_iff.mp h with h | h
  · exact ⟨m, hm, h⟩
  · refine ⟨m + 1, hm.trans_le (by exact_mod_cast Nat.le_succ m), ?_⟩
    rw [pow_succ]
    linarith only [h]

theorem solution(a : ℤ) (ha : a ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    Set.Infinite {N : ℕ | 3 ≤ N ∧
      (N : ℝ) * Real.exp (2 / (a : ℝ)) - (Int.floor ((N : ℝ) * Real.exp (2 / (a : ℝ))) : ℝ)
        < (1 + ε) * Real.log (Real.log (N : ℝ)) / (abs (a : ℝ) * (N : ℝ) * Real.log (N : ℝ))} := by
  let b := a.natAbs
  let s : ℝ := a.sign
  have hb : 0 < b := Int.natAbs_pos.mpr ha
  have hz : a.sign = 1 ∨ a.sign = -1 :=
    ha.lt_or_gt.elim (fun h => .inr (Int.sign_eq_neg_one_of_neg h))
      (fun h => .inl (Int.sign_eq_one_of_pos h))
  have hs : s ^ 2 = 1 := by
    unfold s
    rcases hz with h | h <;> simp [h]
  have habs : |(a : ℝ)| = (b : ℝ) := by
    unfold b
    rw [Nat.cast_natAbs, Int.cast_abs]
  have harg : 2 / (a : ℝ) = 2 * s / b := by
    have hmul : s * (a : ℝ) = (b : ℝ) := by
      unfold s b
      rw [← Int.cast_mul, Int.sign_mul_self, Int.cast_natCast]
    rw [div_eq_div_iff (by exact_mod_cast ha) (by positivity)]
    linear_combination -2 * hmul
  let d := ((b : ℤ) - a.sign).toNat
  let p := ((b : ℤ) + a.sign).toNat
  have hd : (d : ℤ) = (b : ℤ) - a.sign := Int.toNat_of_nonneg (by omega)
  have hp : (p : ℤ) = (b : ℤ) + a.sign := Int.toNat_of_nonneg (by omega)
  have hd' : (d : ℝ) = b - s := by unfold s; exact_mod_cast hd
  have hp' : (p : ℝ) = b + s := by unfold s; exact_mod_cast hp
  apply Set.infinite_of_forall_exists_gt
  intro M
  obtain ⟨n, hlarge, hn⟩ := large_index hs
    (max (max (M : ℝ) 3) (max (Real.exp (Real.exp 1)) (Real.exp (Real.log (2 * b) / ε))))
  simp only [max_lt_iff] at hlarge
  obtain ⟨⟨hM, h3⟩, hbig, hc⟩ := hlarge
  have hn3 : 3 < n := by exact_mod_cast h3
  let q := continuant b d n
  obtain ⟨hlo, hhi⟩ := continuant_bounds (d := d) hb (by omega) n hn3.le
  have hq3 : 3 ≤ q := hn3.le.trans hlo
  refine ⟨q, ⟨hq3, ?_⟩, (show M < n by exact_mod_cast hM).trans_le hlo⟩
  rw [harg, habs]
  let x := (q : ℝ) * Real.exp (2 * s / b)
  obtain ⟨herr, hbound⟩ := approximation hb hs hd' hp' n hn
  have hfloor : (continuant b p n : ℝ) ≤ (⌊x⌋ : ℝ) := by
    have hj : (continuant b p n : ℤ) ≤ ⌊x⌋ := by
      apply Int.le_floor.mpr
      rw [Int.cast_natCast]
      exact sub_nonneg.mp herr
    exact_mod_cast hj
  have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hn0 : (0 : ℝ) < n := by positivity
  refine lt_of_le_of_lt (sub_le_sub_left hfloor x) ?_
  rw [lt_div_iff₀ (by positivity)]
  apply (mul_lt_mul_iff_of_pos_left hn0).mp
  calc
    _ = ((b : ℝ) * q * n * (x - continuant b p n)) * Real.log q := by ring
    _ ≤ 1 * Real.log q := mul_le_mul_of_nonneg_right hbound hlog.le
    _ < _ := by
      rw [one_mul]
      exact log_bound hε (by positivity) hbig hc (by exact_mod_cast hlo) (by exact_mod_cast hhi)
