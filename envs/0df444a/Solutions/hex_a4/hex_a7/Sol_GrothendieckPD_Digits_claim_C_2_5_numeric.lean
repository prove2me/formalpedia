-- Prove2me | solution 1 for GrothendieckPD.Digits.claim_C_2_5_numeric
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T09:09:45.28053+00:00
-- url     : https://prove2.me/submissions/89059837-b00d-480c-8b25-aff8c031597a

import Mathlib
import Definitions.hex_48.hex_36.Def_GrothendieckPD_Digits_ArcsineTail

open GrothendieckPD.Digits

namespace ClaimC25Numeric

def B : ℕ := 1208925819614629174706176

lemma B_pos : (0 : ℝ) < (B : ℝ) := by
  unfold B; norm_num

def step1Aux (a b prev : ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _ + 1, [] =>
    if prev == 0 then [] else [(b * prev) / B]
  | cap + 1, x :: xs =>
    ((a * x + b * prev) / B) :: step1Aux a b x cap xs

def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + listSum xs

def runLoop (a b d : ℕ) : ℕ → ℕ → ℕ → List ℕ → ℕ → ℕ
  | 0, _, _, _, acc => acc
  | steps + 1, k, c_cur, row, acc =>
    let n1 := 2 * k + 1
    let cap1 := min n1 ((681 - n1) / (d - 1)) + 1
    let row1 := step1Aux a b 0 cap1 row
    let c_lo := c_cur / n1
    let acc' := acc + c_lo * listSum row1
    let n2 := 2 * k + 2
    let cap2 := min n2 ((681 - n2) / (d - 1)) + 1
    let row2 := step1Aux a b 0 cap2 row1
    let c_next := (c_cur * n1) / n2
    runLoop a b d steps (k + 1) c_next row2 acc'

def evalI (a b d K : ℕ) : ℕ :=
  runLoop a b d (K + 1) 0 B [B] 0

lemma step1Aux_length (a b prev cap : ℕ) (row : List ℕ) :
    (step1Aux a b prev cap row).length ≤ cap := by
  induction cap generalizing prev row with
  | zero => simp [step1Aux]
  | succ cap ih =>
    cases row with
    | nil =>
      simp only [step1Aux]
      split_ifs <;> simp
    | cons x xs =>
      simp only [step1Aux, List.length_cons]
      exact Nat.succ_le_succ (ih x xs)

lemma step1Aux_getD (a b prev cap : ℕ) (row : List ℕ) (j : ℕ) :
    (step1Aux a b prev cap row).getD j 0 ≤
      (a * row.getD j 0 + b * (if j = 0 then prev else row.getD (j - 1) 0)) / B := by
  induction cap generalizing prev row j with
  | zero => simp [step1Aux]
  | succ cap ih =>
    cases row with
    | nil =>
      cases j with
      | zero =>
        simp only [step1Aux, List.getD_nil, mul_zero, zero_add, ↓reduceIte]
        split_ifs <;> simp
      | succ j' =>
        simp only [step1Aux]
        split_ifs <;> simp
    | cons x xs =>
      cases j with
      | zero => simp [step1Aux]
      | succ j' =>
        simp only [step1Aux, List.getD_cons_succ]
        have h := ih x xs j'
        cases j' with
        | zero => simpa using h
        | succ j'' => simpa using h

lemma listSum_eq_sum_range (l : List ℕ) :
    (listSum l : ℝ) = ∑ j ∈ Finset.range l.length, ((l.getD j 0 : ℕ) : ℝ) := by
  induction l with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum, Nat.cast_add, List.length_cons, Finset.sum_range_succ',
      List.getD_cons_zero, List.getD_cons_succ, ih]
    ring

def RowBound (a b : ℝ) (n : ℕ) (row : List ℕ) : Prop :=
  ∀ j, ((row.getD j 0 : ℕ) : ℝ) / (B : ℝ) ≤
    (Nat.choose n j : ℝ) * a ^ (n - j) * b ^ j

lemma rowBound_init (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : RowBound a b 0 [B] := by
  intro j
  cases j with
  | zero =>
    simp [div_self (ne_of_gt B_pos)]
  | succ j' =>
    simp only [List.getD_cons_succ, List.getD_nil, Nat.cast_zero, zero_div]
    positivity

lemma nat_div_cast_div_le (x : ℕ) :
    (((x / B : ℕ) : ℝ) / (B : ℝ)) ≤ (x : ℝ) / ((B : ℝ) * (B : ℝ)) := by
  have hB : (0 : ℝ) < (B : ℝ) := B_pos
  have h1 : ((x / B : ℕ) : ℝ) ≤ (x : ℝ) / (B : ℝ) := Nat.cast_div_le
  calc
    ((x / B : ℕ) : ℝ) / (B : ℝ) ≤ ((x : ℝ) / (B : ℝ)) / (B : ℝ) :=
      div_le_div_of_nonneg_right h1 hB.le
    _ = (x : ℝ) / ((B : ℝ) * (B : ℝ)) := by rw [div_div]

lemma rowBound_step {a b : ℝ} {a_lo b_lo n cap : ℕ} {row : List ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_lo : (a_lo : ℝ) / (B : ℝ) ≤ a) (hb_lo : (b_lo : ℝ) / (B : ℝ) ≤ b)
    (hrow : RowBound a b n row) :
    RowBound a b (n + 1) (step1Aux a_lo b_lo 0 cap row) := by
  intro j
  have hB : (0 : ℝ) < (B : ℝ) := B_pos
  have hle_nat := step1Aux_getD a_lo b_lo 0 cap row j
  have hle_real :
      (((step1Aux a_lo b_lo 0 cap row).getD j 0 : ℕ) : ℝ) / (B : ℝ) ≤
        (((a_lo * row.getD j 0 + b_lo * (if j = 0 then 0 else row.getD (j - 1) 0)) / B : ℕ) : ℝ) /
          (B : ℝ) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hle_nat) hB.le
  refine hle_real.trans ((nat_div_cast_div_le _).trans ?_)
  cases j with
  | zero =>
    simp only [↓reduceIte, mul_zero, add_zero, Nat.cast_mul, Nat.choose_zero_right, Nat.cast_one,
      Nat.sub_zero, pow_zero, mul_one, one_mul]
    have h0 := hrow 0
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, pow_zero, mul_one, one_mul] at h0
    calc
      ((a_lo : ℝ) * (row.getD 0 0 : ℝ)) / ((B : ℝ) * (B : ℝ))
          = ((a_lo : ℝ) / (B : ℝ)) * ((row.getD 0 0 : ℝ) / (B : ℝ)) := by ring
      _ ≤ a * a ^ n := mul_le_mul ha_lo h0 (by positivity) ha
      _ = a ^ (n + 1) := by rw [pow_succ']
  | succ j' =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_mul]
    have h1 := hrow (j' + 1)
    have h2 := hrow j'
    have hterm1 :
        ((a_lo : ℝ) / (B : ℝ)) * ((row.getD (j' + 1) 0 : ℝ) / (B : ℝ)) ≤
          (Nat.choose n (j' + 1) : ℝ) * a ^ (n - j') * b ^ (j' + 1) := by
      have hm := mul_le_mul ha_lo h1 (by positivity) ha
      refine hm.trans (le_of_eq ?_)
      by_cases hle : j' + 1 ≤ n
      · have hexp : n - j' = (n - (j' + 1)) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      · have hcz : Nat.choose n (j' + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [hcz]
    have hterm2 :
        ((b_lo : ℝ) / (B : ℝ)) * ((row.getD j' 0 : ℝ) / (B : ℝ)) ≤
          (Nat.choose n j' : ℝ) * a ^ (n - j') * b ^ (j' + 1) := by
      have hm := mul_le_mul hb_lo h2 (by positivity) hb
      refine hm.trans (le_of_eq ?_)
      rw [pow_succ']
      ring
    calc
      ((a_lo : ℝ) * (row.getD (j' + 1) 0 : ℝ) + (b_lo : ℝ) * (row.getD j' 0 : ℝ)) /
          ((B : ℝ) * (B : ℝ))
          = ((a_lo : ℝ) / (B : ℝ)) * ((row.getD (j' + 1) 0 : ℝ) / (B : ℝ)) +
              ((b_lo : ℝ) / (B : ℝ)) * ((row.getD j' 0 : ℝ) / (B : ℝ)) := by ring
      _ ≤ (Nat.choose n (j' + 1) : ℝ) * a ^ (n - j') * b ^ (j' + 1) +
            (Nat.choose n j' : ℝ) * a ^ (n - j') * b ^ (j' + 1) := add_le_add hterm1 hterm2
      _ = (Nat.choose (n + 1) (j' + 1) : ℝ) * a ^ ((n + 1) - (j' + 1)) * b ^ (j' + 1) := by
            rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
            ring

lemma listSum_div_le {a b : ℝ} {n M : ℕ} {row : List ℕ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hrow : RowBound a b n row) (hlen : row.length ≤ M) :
    (listSum row : ℝ) / (B : ℝ) ≤
      ∑ j ∈ Finset.range M, (Nat.choose n j : ℝ) * a ^ (n - j) * b ^ j := by
  rw [listSum_eq_sum_range, Finset.sum_div]
  calc
    ∑ j ∈ Finset.range row.length, ((row.getD j 0 : ℕ) : ℝ) / (B : ℝ)
        ≤ ∑ j ∈ Finset.range row.length, (Nat.choose n j : ℝ) * a ^ (n - j) * b ^ j :=
      Finset.sum_le_sum fun j _ => hrow j
    _ ≤ ∑ j ∈ Finset.range M, (Nat.choose n j : ℝ) * a ^ (n - j) * b ^ j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlen) fun _ _ _ => by positivity

noncomputable def cReal (k : ℕ) : ℝ :=
  (Nat.choose (2 * k) k : ℝ) / (4 ^ k : ℝ)

lemma choose_central_step (k : ℕ) :
    (k + 1) * Nat.choose (2 * k + 2) (k + 1) = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by
  have h1 : (2 * k + 1 + 1) * Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1 + 1) (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (2 * k + 1) k
  have h2 : (2 * k + 1) * Nat.choose (2 * k) k = Nat.choose (2 * k + 1) (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (2 * k) k
  have hsym : Nat.choose (2 * k + 1) k = Nat.choose (2 * k + 1) (k + 1) := by
    have := Nat.choose_symm_add (a := k) (b := k + 1)
    rw [show k + (k + 1) = 2 * k + 1 by omega] at this
    exact this
  rw [hsym] at h1
  linarith

lemma cReal_succ (k : ℕ) :
    cReal (k + 1) = cReal k * (2 * k + 1 : ℝ) / (2 * k + 2 : ℝ) := by
  unfold cReal
  have hnat : ((k + 1 : ℝ)) * (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) =
      2 * (2 * k + 1 : ℝ) * (Nat.choose (2 * k) k : ℝ) := by
    exact_mod_cast choose_central_step k
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  have h2k2 : (2 * k + 2 : ℝ) ≠ 0 := by positivity
  have h4k : (4 : ℝ) ^ k ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
  linarith

noncomputable def innerBinom (a b : ℝ) (d n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (min n ((681 - n) / (d - 1)) + 1),
    (Nat.choose n j : ℝ) * a ^ (n - j) * b ^ j

lemma runLoop_bound (a b : ℝ) (a_lo b_lo d : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_lo : (a_lo : ℝ) / (B : ℝ) ≤ a) (hb_lo : (b_lo : ℝ) / (B : ℝ) ≤ b)
    (steps k c_cur : ℕ) (row : List ℕ) (acc : ℕ)
    (hc : (c_cur : ℝ) / (B : ℝ) ≤ cReal k)
    (hrow : RowBound a b (2 * k) row)
    (hacc : (acc : ℝ) / ((B : ℝ) * (B : ℝ)) ≤
      ∑ j ∈ Finset.range k, (cReal j / (2 * j + 1 : ℝ)) * innerBinom a b d (2 * j + 1)) :
    ((runLoop a_lo b_lo d steps k c_cur row acc : ℕ) : ℝ) / ((B : ℝ) * (B : ℝ)) ≤
      ∑ j ∈ Finset.range (k + steps),
        (cReal j / (2 * j + 1 : ℝ)) * innerBinom a b d (2 * j + 1) := by
  induction steps generalizing k c_cur row acc with
  | zero =>
    simpa [runLoop] using hacc
  | succ steps ih =>
    simp only [runLoop]
    set n1 := 2 * k + 1
    set cap1 := min n1 ((681 - n1) / (d - 1)) + 1
    set row1 := step1Aux a_lo b_lo 0 cap1 row
    set c_lo := c_cur / n1
    set acc' := acc + c_lo * listSum row1
    set n2 := 2 * k + 2
    set cap2 := min n2 ((681 - n2) / (d - 1)) + 1
    set row2 := step1Aux a_lo b_lo 0 cap2 row1
    set c_next := (c_cur * n1) / n2
    have hrow1 : RowBound a b n1 row1 := rowBound_step ha hb ha_lo hb_lo hrow
    have hrow2 : RowBound a b (2 * (k + 1)) row2 := by
      simpa [n1, n2, Nat.mul_add] using rowBound_step ha hb ha_lo hb_lo hrow1
    have hlen1 : row1.length ≤ cap1 := step1Aux_length a_lo b_lo 0 cap1 row
    have hsum1 : (listSum row1 : ℝ) / (B : ℝ) ≤ innerBinom a b d n1 :=
      listSum_div_le ha hb hrow1 hlen1
    have hclo : (c_lo : ℝ) / (B : ℝ) ≤ cReal k / (2 * k + 1 : ℝ) := by
      have h1 : (c_lo : ℝ) ≤ (c_cur : ℝ) / (n1 : ℝ) := Nat.cast_div_le
      have hn1_pos : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
      calc
        (c_lo : ℝ) / (B : ℝ) ≤ ((c_cur : ℝ) / (n1 : ℝ)) / (B : ℝ) :=
          div_le_div_of_nonneg_right h1 B_pos.le
        _ = ((c_cur : ℝ) / (B : ℝ)) / (2 * k + 1 : ℝ) := by
          simp only [n1, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
          ring
        _ ≤ cReal k / (2 * k + 1 : ℝ) :=
          div_le_div_of_nonneg_right hc hn1_pos.le
    have hc_next : (c_next : ℝ) / (B : ℝ) ≤ cReal (k + 1) := by
      have h1 : (c_next : ℝ) ≤ ((c_cur * n1 : ℕ) : ℝ) / (n2 : ℝ) := Nat.cast_div_le
      have hn2_pos : (0 : ℝ) < (2 * k + 2 : ℝ) := by positivity
      calc
        (c_next : ℝ) / (B : ℝ) ≤ (((c_cur * n1 : ℕ) : ℝ) / (n2 : ℝ)) / (B : ℝ) :=
          div_le_div_of_nonneg_right h1 B_pos.le
        _ = ((c_cur : ℝ) / (B : ℝ)) * (2 * k + 1 : ℝ) / (2 * k + 2 : ℝ) := by
          simp only [n1, n2, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
          ring
        _ ≤ cReal k * (2 * k + 1 : ℝ) / (2 * k + 2 : ℝ) := by
          apply div_le_div_of_nonneg_right _ hn2_pos.le
          exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = cReal (k + 1) := (cReal_succ k).symm
    have hacc' : (acc' : ℝ) / ((B : ℝ) * (B : ℝ)) ≤
        ∑ j ∈ Finset.range (k + 1),
          (cReal j / (2 * j + 1 : ℝ)) * innerBinom a b d (2 * j + 1) := by
      rw [Finset.sum_range_succ]
      have hterm :
          ((c_lo * listSum row1 : ℕ) : ℝ) / ((B : ℝ) * (B : ℝ)) ≤
            (cReal k / (2 * k + 1 : ℝ)) * innerBinom a b d (2 * k + 1) := by
        rw [Nat.cast_mul]
        calc
          ((c_lo : ℝ) * (listSum row1 : ℝ)) / ((B : ℝ) * (B : ℝ))
              = ((c_lo : ℝ) / (B : ℝ)) * ((listSum row1 : ℝ) / (B : ℝ)) := by ring
          _ ≤ (cReal k / (2 * k + 1 : ℝ)) * innerBinom a b d (2 * k + 1) := by
            apply mul_le_mul hclo hsum1 (by positivity)
            unfold cReal; positivity
      calc
        (acc' : ℝ) / ((B : ℝ) * (B : ℝ))
            = (acc : ℝ) / ((B : ℝ) * (B : ℝ)) +
                ((c_lo * listSum row1 : ℕ) : ℝ) / ((B : ℝ) * (B : ℝ)) := by
              simp only [acc', Nat.cast_add]; ring
        _ ≤ (∑ j ∈ Finset.range k,
              (cReal j / (2 * j + 1 : ℝ)) * innerBinom a b d (2 * j + 1)) +
            (cReal k / (2 * k + 1 : ℝ)) * innerBinom a b d (2 * k + 1) :=
          add_le_add hacc hterm
    have hres := ih (k + 1) c_next row2 acc' hc_next hrow2 hacc'
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hres

lemma evalI_bound (a b : ℝ) (a_lo b_lo d K : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_lo : (a_lo : ℝ) / (B : ℝ) ≤ a) (hb_lo : (b_lo : ℝ) / (B : ℝ) ≤ b) :
    ((evalI a_lo b_lo d K : ℕ) : ℝ) / ((B : ℝ) * (B : ℝ)) ≤
      ∑ k ∈ Finset.range (K + 1),
        (cReal k / (2 * k + 1 : ℝ)) * innerBinom a b d (2 * k + 1) := by
  have hc0 : (B : ℝ) / (B : ℝ) ≤ cReal 0 := by
    simp [cReal, div_self (ne_of_gt B_pos)]
  have hrow0 : RowBound a b (2 * 0) [B] := by
    simpa using rowBound_init a b ha hb
  have hacc0 : ((0 : ℕ) : ℝ) / ((B : ℝ) * (B : ℝ)) ≤
      ∑ j ∈ Finset.range 0, (cReal j / (2 * j + 1 : ℝ)) * innerBinom a b d (2 * j + 1) := by
    simp
  simpa [evalI] using runLoop_bound a b a_lo b_lo d ha hb ha_lo hb_lo (K + 1) 0 B [B] 0
    hc0 hrow0 hacc0

lemma binom_poly_coeff_zero_of_lt (a b : ℝ) (d : ℕ) (hd : 1 ≤ d) (n m : ℕ) (hmn : m < n) :
    ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ d) ^ n).coeff m = 0 := by
  have hfac : Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ d =
      Polynomial.X * (Polynomial.C a + Polynomial.C b * Polynomial.X ^ (d - 1)) := by
    have hd1 : d = (d - 1) + 1 := by omega
    conv_lhs => rw [hd1, pow_succ']
    ring
  rw [hfac, mul_pow, Polynomial.coeff_X_pow_mul']
  simp [Nat.not_le.mpr hmn]

lemma binom_poly_sum_coeff (a b : ℝ) (d n : ℕ) (hd : 2 ≤ d) (hn1 : 1 ≤ n) (hn2 : n ≤ 681) :
    ∑ m ∈ Finset.Icc 1 681,
      ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ d) ^ n).coeff m =
      innerBinom a b d n := by
  have hpow : (Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ d) ^ n =
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C ((Nat.choose n j : ℝ) * a ^ (n - j) * b ^ j) *
          Polynomial.X ^ (n + (d - 1) * j) := by
    rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : d * j + (n - j) = n + (d - 1) * j := by
      have : (d - 1) * j + j = d * j := by
        rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left j (by omega))]
      omega
    calc
      (Polynomial.C b * Polynomial.X ^ d) ^ j * (Polynomial.C a * Polynomial.X) ^ (n - j) *
          (Nat.choose n j : Polynomial ℝ)
          = Polynomial.C (b ^ j) * Polynomial.X ^ (d * j) *
              (Polynomial.C (a ^ (n - j)) * Polynomial.X ^ (n - j)) *
              Polynomial.C (Nat.choose n j : ℝ) := by
            rw [mul_pow, mul_pow, ← map_pow, ← map_pow, ← pow_mul, Polynomial.C_eq_natCast]
      _ = Polynomial.C ((Nat.choose n j : ℝ) * a ^ (n - j) * b ^ j) *
            Polynomial.X ^ (d * j + (n - j)) := by
            rw [pow_add, map_mul, map_mul]
            ring
      _ = Polynomial.C ((Nat.choose n j : ℝ) * a ^ (n - j) * b ^ j) *
            Polynomial.X ^ (n + (d - 1) * j) := by rw [hexp]
  simp_rw [hpow, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_comm]
  have hinner : ∀ j ∈ Finset.range (n + 1),
      (∑ m ∈ Finset.Icc 1 681,
        if m = n + (d - 1) * j then (Nat.choose n j : ℝ) * a ^ (n - j) * b ^ j else 0) =
      if j < min n ((681 - n) / (d - 1)) + 1 then
        (Nat.choose n j : ℝ) * a ^ (n - j) * b ^ j else 0 := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_ite_eq']
    congr 1
    simp only [Finset.mem_Icc]
    apply propext
    constructor
    · intro ⟨_, hle⟩
      have hd1 : 0 < d - 1 := by omega
      have hdiv : j ≤ (681 - n) / (d - 1) := by
        rw [Nat.le_div_iff_mul_le hd1]
        rw [mul_comm]
        omega
      omega
    · intro hlt
      have hd1 : 0 < d - 1 := by omega
      have hdiv : j ≤ (681 - n) / (d - 1) := by omega
      have hmul : (d - 1) * j ≤ 681 - n := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hd1).mp hdiv
      omega
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  unfold innerBinom
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma arcsinHead_ge_evalI {i d K a_lo b_lo : ℕ} {a b : ℝ}
    (hd : 2 ≤ d) (hK : K ≤ 340) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha_lo : (a_lo : ℝ) / (B : ℝ) ≤ a) (hb_lo : (b_lo : ℝ) / (B : ℝ) ≤ b)
    (hpoly : corrPolyAbs i = Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ d) :
    (2 / Real.pi) * (((evalI a_lo b_lo d K : ℕ) : ℝ) / ((B : ℝ) * (B : ℝ))) ≤ arcsinHead i := by
  have hpi : 0 < 2 / Real.pi := by positivity
  have hhead : arcsinHead i =
      (2 / Real.pi) * ∑ k ∈ Finset.range 341,
        (cReal k / (2 * k + 1 : ℝ)) * innerBinom a b d (2 * k + 1) := by
    unfold arcsinHead arcsinCoef
    rw [← Finset.mul_sum]
    congr 1
    have hrange : ∀ m ∈ Finset.Icc 1 681,
        (∑ k ∈ Finset.range m,
          ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) *
            ((corrPolyAbs i) ^ (2 * k + 1)).coeff m) =
        ∑ k ∈ Finset.range 341,
          ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) *
            ((corrPolyAbs i) ^ (2 * k + 1)).coeff m := by
      intro m hm
      have hm_le : m ≤ 681 := (Finset.mem_Icc.mp hm).2
      rw [hpoly]
      have h1 :
          ∑ k ∈ Finset.range (min m 341),
            ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) *
              ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ d) ^ (2 * k + 1)).coeff m =
          ∑ k ∈ Finset.range m,
            ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) *
              ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ d) ^ (2 * k + 1)).coeff m := by
        refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun k hk hkn => ?_
        simp only [Finset.mem_range] at hk hkn
        have hlt : m < 2 * k + 1 := by omega
        rw [binom_poly_coeff_zero_of_lt a b d (by omega) (2 * k + 1) m hlt, mul_zero]
      have h2 :
          ∑ k ∈ Finset.range (min m 341),
            ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) *
              ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ d) ^ (2 * k + 1)).coeff m =
          ∑ k ∈ Finset.range 341,
            ((Nat.choose (2 * k) k : ℝ) / (4 ^ k * (2 * k + 1))) *
              ((Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X ^ d) ^ (2 * k + 1)).coeff m := by
        refine Finset.sum_subset (Finset.range_mono (min_le_right _ _)) fun k hk hkn => ?_
        simp only [Finset.mem_range] at hk hkn
        have hlt : m < 2 * k + 1 := by omega
        rw [binom_poly_coeff_zero_of_lt a b d (by omega) (2 * k + 1) m hlt, mul_zero]
      exact h1.symm.trans h2
    rw [Finset.sum_congr rfl hrange, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_le : k ≤ 340 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← Finset.mul_sum, hpoly, binom_poly_sum_coeff a b d (2 * k + 1) hd (by omega) (by omega)]
    unfold cReal
    rw [div_div]
  rw [hhead]
  refine mul_le_mul_of_nonneg_left ?_ hpi.le
  refine (evalI_bound a b a_lo b_lo d K ha hb ha_lo hb_lo).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun k _ _ => ?_
  unfold cReal innerBinom
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg fun _ _ => by positivity

lemma corrPolyAbs_binom (i d : ℕ) (hd : d ∈ tableDegrees) (hd1 : d ≠ 1)
    (hzero : ∀ m ∈ tableDegrees, m ≠ 1 → m ≠ d → pcoef i m = 0) :
    corrPolyAbs i = Polynomial.C |pcoef i 1| * Polynomial.X +
      Polynomial.C |pcoef i d| * Polynomial.X ^ d := by
  unfold corrPolyAbs
  have h1 : (1 : ℕ) ∈ tableDegrees := by decide
  rw [← Finset.add_sum_erase _ _ h1]
  have hd' : d ∈ tableDegrees.erase 1 := Finset.mem_erase.mpr ⟨hd1, hd⟩
  rw [← Finset.add_sum_erase _ _ hd']
  have hrest : ∑ m ∈ (tableDegrees.erase 1).erase d,
      Polynomial.C |pcoef i m| * Polynomial.X ^ m = 0 := by
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [Finset.mem_erase] at hm
    rw [hzero m hm.2.2 hm.2.1 hm.1, abs_zero, map_zero, zero_mul]
  rw [hrest, add_zero, pow_one]

-- Exact verified Nat lower bounds for i = 19..31
lemma eval_19 :
    2142163504934559964296785239982526492050715049864 ≤
      evalI 120892581961462917470617 1088033237653166257235558 13 40 := by decide +kernel

lemma eval_20 :
    2179931978126116198736375079992623515346912249621 ≤
      evalI 634686055297680316720742 574239764316948857985433 13 89 := by decide +kernel

lemma eval_21 :
    2182553744479280979710153958331060951962340871423 ≤
      evalI 664909200788045925195814 544016618826583213242586 13 96 := by decide +kernel

lemma eval_22 :
    2199782145897004470373746668254258248014741772947 ≤
      evalI 846248073730240388444400 362677745884388786261775 13 136 := by decide +kernel

lemma eval_23 :
    2202964972545188585265451335963986776374452472539 ≤
      evalI 876471219220606151661977 332454600394023023044198 13 144 := by decide +kernel

lemma eval_24 :
    2213248802702287384956107809015527835622726194042 ≤
      evalI 967140655691703218872358 241785163922925919566042 13 185 := by decide +kernel

lemma eval_25 :
    2234097905685640297917935809609032103675125859960 ≤
      evalI 1118256383143531865710630 90669436471097272727770 13 300 := by decide +kernel

lemma eval_26 :
    2239184115896028865853201139474333286328267898023 ≤
      evalI 1148479528633897665437767 60446290980731509268408 13 327 := by decide +kernel

lemma eval_27 :
    2131075283934004523637868662465446042346932661244 ≤
      evalI 120892581961462917470617 1088033237653166257235558 15 36 := by decide +kernel

lemma eval_28 :
    2155989382550388087663803752851130506620230707719 ≤
      evalI 453347182355485940514816 755578637259143234191360 15 61 := by decide +kernel

lemma eval_29 :
    2158521096730899493101020083524419306635873834314 ≤
      evalI 483570327845851669882470 725355491768777504823705 15 65 := by decide +kernel

lemma eval_30 :
    2190304891818799029501752309211337235076133209260 ≤
      evalI 816024928239874572034086 392900891374754566404314 15 122 := by decide +kernel

lemma eval_31 :
    2193684146964080521997176165522504027440296307289 ≤
      evalI 846248073730240388444400 362677745884388786261775 15 130 := by decide +kernel

lemma head_bound_of_eval {i d K a_lo b_lo S : ℕ}
    (hd : d ∈ tableDegrees) (hd2 : 2 ≤ d) (hK : K ≤ 340)
    (hzero : ∀ m ∈ tableDegrees, m ≠ 1 → m ≠ d → pcoef i m = 0)
    (ha_lo : (a_lo : ℝ) / (B : ℝ) ≤ |pcoef i 1|)
    (hb_lo : (b_lo : ℝ) / (B : ℝ) ≤ |pcoef i d|)
    (hS : S ≤ evalI a_lo b_lo d K) :
    (2 / Real.pi) * ((S : ℝ) / ((B : ℝ) * (B : ℝ))) ≤ arcsinHead i := by
  have hpoly := corrPolyAbs_binom i d hd (by omega) hzero
  have h1 := arcsinHead_ge_evalI hd2 hK (abs_nonneg _) (abs_nonneg _) ha_lo hb_lo hpoly
  have h2 : (S : ℝ) / ((B : ℝ) * (B : ℝ)) ≤
      ((evalI a_lo b_lo d K : ℕ) : ℝ) / ((B : ℝ) * (B : ℝ)) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hS) (by positivity)
  exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1

lemma two_div_pi_gt : (2 * 10 ^ 20 / 314159265358979323847 : ℝ) ≤ 2 / Real.pi := by
  have hpi : Real.pi < 3.14159265358979323847 := Real.pi_lt_d20
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [div_le_div_iff₀ (by norm_num) hpi_pos]
  linarith

lemma term_le {i : ℕ} {c : ℝ} (hl : 0 ≤ lam i) (hc : c ≤ arcsinHead i) :
    lam i * (1 - arcsinHead i) ≤ lam i * (1 - c) :=
  mul_le_mul_of_nonneg_left (sub_le_sub_left hc 1) hl

noncomputable def termUB (i S : ℕ) : ℝ :=
  lam i * (1 - (2 * 10 ^ 20 / 314159265358979323847 : ℝ) *
    ((S : ℝ) / ((B : ℝ) * (B : ℝ))))

lemma head_scaled {i d K a_lo b_lo S : ℕ}
    (hd : d ∈ tableDegrees) (hd2 : 2 ≤ d) (hK : K ≤ 340)
    (hzero : ∀ m ∈ tableDegrees, m ≠ 1 → m ≠ d → pcoef i m = 0)
    (ha_lo : (a_lo : ℝ) / (B : ℝ) ≤ |pcoef i 1|)
    (hb_lo : (b_lo : ℝ) / (B : ℝ) ≤ |pcoef i d|)
    (hS : S ≤ evalI a_lo b_lo d K)
    (hl : 0 ≤ lam i) :
    lam i * (1 - arcsinHead i) ≤ termUB i S := by
  refine term_le hl ?_
  have h1 := head_bound_of_eval hd hd2 hK hzero ha_lo hb_lo hS
  exact (mul_le_mul_of_nonneg_right two_div_pi_gt (by positivity)).trans h1

lemma zero_d13 (i : ℕ) (h : ∀ m, m ≤ 15 → m ≠ 1 → m ≠ 13 → pcoef i m = 0) :
    ∀ m ∈ tableDegrees, m ≠ 1 → m ≠ 13 → pcoef i m = 0 :=
  fun m hm => h m (Finset.mem_Icc.mp hm).2

lemma zero_d15 (i : ℕ) (h : ∀ m, m ≤ 15 → m ≠ 1 → m ≠ 15 → pcoef i m = 0) :
    ∀ m ∈ tableDegrees, m ≠ 1 → m ≠ 15 → pcoef i m = 0 :=
  fun m hm => h m (Finset.mem_Icc.mp hm).2

lemma final_rat_ineq :
    termUB 19 2142163504934559964296785239982526492050715049864 +
    termUB 20 2179931978126116198736375079992623515346912249621 +
    termUB 21 2182553744479280979710153958331060951962340871423 +
    termUB 22 2199782145897004470373746668254258248014741772947 +
    termUB 23 2202964972545188585265451335963986776374452472539 +
    termUB 24 2213248802702287384956107809015527835622726194042 +
    termUB 25 2234097905685640297917935809609032103675125859960 +
    termUB 26 2239184115896028865853201139474333286328267898023 +
    termUB 27 2131075283934004523637868662465446042346932661244 +
    termUB 28 2155989382550388087663803752851130506620230707719 +
    termUB 29 2158521096730899493101020083524419306635873834314 +
    termUB 30 2190304891818799029501752309211337235076133209260 +
    termUB 31 2193684146964080521997176165522504027440296307289 +
    lam 17 * (6.982e-54 : ℝ) + lam 18 * (1.223e-13 : ℝ) <
    (0.000002623422117515 : ℝ) := by
  unfold termUB lam B
  norm_num

lemma bound_19 : lam 19 * (1 - arcsinHead 19) ≤ termUB 19 2142163504934559964296785239982526492050715049864 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d13 19 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 13 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_19 (by unfold lam; norm_num)

lemma bound_20 : lam 20 * (1 - arcsinHead 20) ≤ termUB 20 2179931978126116198736375079992623515346912249621 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d13 20 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 13 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_20 (by unfold lam; norm_num)

lemma bound_21 : lam 21 * (1 - arcsinHead 21) ≤ termUB 21 2182553744479280979710153958331060951962340871423 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d13 21 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 13 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_21 (by unfold lam; norm_num)

lemma bound_22 : lam 22 * (1 - arcsinHead 22) ≤ termUB 22 2199782145897004470373746668254258248014741772947 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d13 22 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 13 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_22 (by unfold lam; norm_num)

lemma bound_23 : lam 23 * (1 - arcsinHead 23) ≤ termUB 23 2202964972545188585265451335963986776374452472539 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d13 23 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 13 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_23 (by unfold lam; norm_num)

lemma bound_24 : lam 24 * (1 - arcsinHead 24) ≤ termUB 24 2213248802702287384956107809015527835622726194042 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d13 24 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 13 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_24 (by unfold lam; norm_num)

lemma bound_25 : lam 25 * (1 - arcsinHead 25) ≤ termUB 25 2234097905685640297917935809609032103675125859960 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d13 25 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 13 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_25 (by unfold lam; norm_num)

lemma bound_26 : lam 26 * (1 - arcsinHead 26) ≤ termUB 26 2239184115896028865853201139474333286328267898023 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d13 26 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 13 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 14 | 15 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_26 (by unfold lam; norm_num)

lemma bound_27 : lam 27 * (1 - arcsinHead 27) ≤ termUB 27 2131075283934004523637868662465446042346932661244 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d15 27 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 15 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_27 (by unfold lam; norm_num)

lemma bound_28 : lam 28 * (1 - arcsinHead 28) ≤ termUB 28 2155989382550388087663803752851130506620230707719 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d15 28 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 15 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_28 (by unfold lam; norm_num)

lemma bound_29 : lam 29 * (1 - arcsinHead 29) ≤ termUB 29 2158521096730899493101020083524419306635873834314 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d15 29 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 15 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_29 (by unfold lam; norm_num)

lemma bound_30 : lam 30 * (1 - arcsinHead 30) ≤ termUB 30 2190304891818799029501752309211337235076133209260 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d15 30 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 15 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_30 (by unfold lam; norm_num)

lemma bound_31 : lam 31 * (1 - arcsinHead 31) ≤ termUB 31 2193684146964080521997176165522504027440296307289 :=
  head_scaled (by decide) (by omega) (by omega)
    (zero_d15 31 fun m hm h1 h2 => by match m with | 1 => exact absurd rfl h1 | 15 => exact absurd rfl h2 | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => rfl | _ + 16 => omega)
    (by unfold B pcoef; norm_num) (by unfold B pcoef; norm_num) eval_31 (by unfold lam; norm_num)

end ClaimC25Numeric

theorem solution :
    (∑ i ∈ Finset.Icc 19 31, lam i * (1 - arcsinHead i)) +
        lam 17 * (6.982e-54 : ℝ) + lam 18 * (1.223e-13 : ℝ) <
      (0.000002623422117515 : ℝ) := by
  have hsum : (∑ i ∈ Finset.Icc 19 31, lam i * (1 - arcsinHead i)) =
      lam 19 * (1 - arcsinHead 19) + lam 20 * (1 - arcsinHead 20) +
      lam 21 * (1 - arcsinHead 21) + lam 22 * (1 - arcsinHead 22) +
      lam 23 * (1 - arcsinHead 23) + lam 24 * (1 - arcsinHead 24) +
      lam 25 * (1 - arcsinHead 25) + lam 26 * (1 - arcsinHead 26) +
      lam 27 * (1 - arcsinHead 27) + lam 28 * (1 - arcsinHead 28) +
      lam 29 * (1 - arcsinHead 29) + lam 30 * (1 - arcsinHead 30) +
      lam 31 * (1 - arcsinHead 31) := by
    have : Finset.Icc 19 31 = {19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31} := by decide
    rw [this]
    simp [Finset.sum_insert, Finset.sum_singleton]
    ring
  rw [hsum]
  open ClaimC25Numeric in
  have hle := add_le_add
    (add_le_add
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
          bound_19 bound_20) bound_21) bound_22) bound_23) bound_24) bound_25) bound_26)
        bound_27) bound_28) bound_29) bound_30) bound_31)
      (le_refl (lam 17 * (6.982e-54 : ℝ))))
    (le_refl (lam 18 * (1.223e-13 : ℝ)))
  exact hle.trans_lt ClaimC25Numeric.final_rat_ineq
