-- Prove2me | solution 1 for ParityEntropyCodeV3.linear_code_signed_indicator_exact_rayleigh
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:23:15.877384+00:00
-- url     : https://prove2.me/submissions/d9a7e898-1856-4df2-99ba-f52774538b87

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem pe_spin_add (k j y : Nat) (h : j < k) : spinBit (2 ^ k + y) j = spinBit y j := by
  unfold spinBit
  have h1 : (2 ^ k + y).testBit j = y.testBit j := Nat.testBit_two_pow_add_gt h y
  have e : ∀ z : Nat, ((z >>> j) % 2 == 0) = !(z.testBit j) := by
    intro z
    rw [Nat.testBit, Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (z >>> j) with h | h <;> simp [h]
  rw [e, e, h1]

theorem pe_walsh_add (n : Nat) : ∀ (S k y : Nat), n ≤ k → walsh n S (2 ^ k + y) = walsh n S y := by
  induction n with
  | zero => intro S k y _; simp [walsh]
  | succ n ih =>
    intro S k y hk
    simp only [walsh]
    rw [ih S k y (by omega), pe_spin_add k n y (by omega)]

theorem pe_walsh_mod (n : Nat) : ∀ (S x : Nat), walsh n (S % 2 ^ n) x = walsh n S x := by
  induction n with
  | zero => intro S x; simp [walsh]
  | succ n ih =>
    intro S x
    have hb : ((S % 2 ^ (n+1)) >>> n) % 2 = (S >>> n) % 2 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ]
      rw [Nat.mod_mul_right_div_self, Nat.mod_mod]
    have hm : S % 2 ^ (n+1) % 2 ^ n = S % 2 ^ n := by
      rw [Nat.pow_succ]; exact Nat.mod_mul_right_mod S (2^n) 2
    simp only [walsh]
    rw [hb]
    have := ih (S % 2 ^ (n+1)) x
    rw [hm] at this
    simp only [← this, ih S x]

theorem pe_spin_low (n y : Nat) (h : y < 2 ^ n) : spinBit y n = 1 := by
  unfold spinBit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; simp

theorem pe_spin_high (n y : Nat) (h : y < 2 ^ n) : spinBit (2 ^ n + y) n = -1 := by
  unfold spinBit
  rw [Nat.shiftRight_eq_div_pow]
  have : (2 ^ n + y) / 2 ^ n = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt h]
  rw [this]; simp

theorem pe_sum_split (m : Nat) (f : Nat → Int) :
    sumRange (2 * m) f = sumRange m f + sumRange m (fun y => f (m + y)) := by
  have : ∀ j, sumRange (m + j) f = sumRange m f + sumRange j (fun y => f (m + y)) := by
    intro j
    induction j with
    | zero => simp [sumRange]
    | succ j ih => rw [show m + (j+1) = (m+j)+1 from rfl, sumRange, sumRange, ih]; ring
  rw [two_mul]; exact this m

theorem pe_sumRange_congr (m : Nat) (f g : Nat → Int) (h : ∀ x, x < m → f x = g x) :
    sumRange m f = sumRange m g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumRange]; rw [ih (fun x hx => h x (by omega)), h m (by omega)]

theorem pe_sumRange_const (m : Nat) (c : Int) : sumRange m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih]; push_cast; ring

theorem pe_sumRange_neg (m : Nat) (f : Nat → Int) : sumRange m (fun x => - f x) = - sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih]; ring

theorem pe_orth (n : Nat) : ∀ S T : Nat,
    sumRange (2 ^ n) (fun x => walsh n S x * walsh n T x) =
      if S % 2 ^ n == T % 2 ^ n then ((2 ^ n : Nat) : Int) else 0 := by
  induction n with
  | zero => intro S T; simp [sumRange, walsh, Nat.mod_one]
  | succ n ih =>
    intro S T
    have hp : 2 ^ (n+1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
    rw [hp, pe_sum_split]
    -- bits
    have hSd : S % 2 ^ (n+1) = (S >>> n) % 2 * 2 ^ n + S % 2 ^ n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mod_mul]; ring
    have hTd : T % 2 ^ (n+1) = (T >>> n) % 2 * 2 ^ n + T % 2 ^ n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mod_mul]; ring
    have hSl : S % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
    have hTl : T % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
    have hs2 := Nat.mod_two_eq_zero_or_one (S >>> n)
    have ht2 := Nat.mod_two_eq_zero_or_one (T >>> n)
    have hhigh : ∀ y, y < 2 ^ n →
        walsh (n+1) S (2 ^ n + y) * walsh (n+1) T (2 ^ n + y) =
        (if (S >>> n) % 2 == 1 then (-1 : Int) else 1) * (if (T >>> n) % 2 == 1 then (-1 : Int) else 1) *
          (walsh n S y * walsh n T y) := by
      intro y hy
      simp only [walsh, pe_spin_high n y hy, pe_walsh_add n S n y le_rfl, pe_walsh_add n T n y le_rfl]
      split_ifs <;> simp
    have hlow' : ∀ x, x < 2 ^ n → (walsh (n+1) S x * walsh (n+1) T x) =
        (if (S >>> n) % 2 == 1 then (1:Int) else 1) * (if (T >>> n) % 2 == 1 then (1 : Int) else 1) *
          (walsh n S x * walsh n T x) := by
      intro x hx
      simp only [walsh, pe_spin_low n x hx]
      split_ifs <;> simp
    rw [pe_sumRange_congr _ _ (fun x => (if (S >>> n) % 2 == 1 then (1:Int) else 1) * (if (T >>> n) % 2 == 1 then (1 : Int) else 1) *
          (walsh n S x * walsh n T x)) hlow',
        pe_sumRange_congr _ _ (fun y => (if (S >>> n) % 2 == 1 then (-1 : Int) else 1) * (if (T >>> n) % 2 == 1 then (-1 : Int) else 1) *
          (walsh n S y * walsh n T y)) (fun y hy => hhigh y hy)]
    have key : ∀ (a b : Int), sumRange (2 ^ n) (fun x => a * b * (walsh n S x * walsh n T x)) = a * b * sumRange (2 ^ n) (fun x => walsh n S x * walsh n T x) := by
      intro a b
      generalize 2 ^ n = m
      induction m with
      | zero => simp [sumRange]
      | succ m ih => simp only [sumRange, ih]; ring
    rw [key, key, ih S T]
    rw [hp] at hSd hTd
    simp only [hSd, hTd]
    rcases hs2 with h1 | h1 <;> rcases ht2 with h2 | h2 <;>
    simp [h1, h2, hp] <;> first | omega | skip

theorem pe_sumRange_add (m : Nat) (f g : Nat → Int) :
    sumRange m (fun x => f x + g x) = sumRange m f + sumRange m g := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih]; ring

theorem pe_sumRange_mul (m : Nat) (c : Int) (f : Nat → Int) :
    sumRange m (fun x => c * f x) = c * sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih]; ring

theorem pe_walsh_zero (n x : Nat) : walsh n 0 x = 1 := by
  induction n with
  | zero => simp [walsh]
  | succ n ih => simp [walsh, ih]

theorem pe_sumRange_eq (m : Nat) (f : Nat → Int) : sumRange m f = ∑ x ∈ Finset.range m, f x := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => rw [Finset.sum_range_succ, sumRange, ih]

theorem pe_sumRange_xor (n k : Nat) (hk : k < n) (f : Nat → Int) :
    sumRange (2 ^ n) (fun x => f (x ^^^ (1 <<< k))) = sumRange (2 ^ n) f := by
  rw [pe_sumRange_eq, pe_sumRange_eq]
  have h1 : (1 <<< k) = 2 ^ k := by rw [Nat.one_shiftLeft]
  have hlt : ∀ x, x < 2 ^ n → x ^^^ 2 ^ k < 2 ^ n := by
    intro x hx
    exact Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by norm_num) hk)
  apply Finset.sum_nbij' (fun x => x ^^^ (1 <<< k)) (fun x => x ^^^ (1 <<< k))
  · intro x hx; simp only [Finset.mem_range] at hx ⊢; rw [h1]; exact hlt x hx
  · intro x hx; simp only [Finset.mem_range] at hx ⊢; rw [h1]; exact hlt x hx
  · intro x _; simp
  · intro x _; simp
  · intro x _; rfl

theorem pe_sumRange_sub (m : Nat) (f g : Nat → Int) :
    sumRange m (fun x => f x - g x) = sumRange m f - sumRange m g := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih]; ring

theorem solution
    (n : Nat) (rho : Nat -> Int) (q p pow2r : Int) (inC inC0 : Nat -> Bool)
    (hsub : ∀ x, x < 2 ^ n -> inC0 x = true -> inC x = true)
    (hdist : ∀ x i, x < 2 ^ n -> i < n -> inC x = true -> inC (x ^^^ (1 <<< i)) = false)
    (hbal : sumRange (2 ^ n) (fun x => signedSubcodeInd inC inC0 x) = 0)
    (hR : 0 < totalRateSum rho n) (hp0 : 0 < p) (hpq : p < q) (hpow : 2 ≤ pow2r) :
    let W := (q - p) + p * pow2r
    let D := 2 * (q - p) + p * pow2r
    let R := totalRateSum rho n
    let cardC := sumRange (2 ^ n) (fun x => if inC x then 1 else 0)
    let microMean := sumRange (2 ^ n) (fun x => codeWeight q p pow2r inC x * signedSubcodeInd inC inC0 x)
    let microVar := sumRange (2 ^ n) (fun x =>
      codeWeight q p pow2r inC x * (signedSubcodeInd inC inC0 x * signedSubcodeInd inC inC0 x))
    let microDir2 := microCodeDir2Prefix n rho q p pow2r inC inC0 n
    (0 < W) ∧ (0 < D) ∧
    (microMean = 0) ∧
    (microVar = W * cardC) ∧
    (∀ x i, x < 2 ^ n -> i < n -> inC x = true ->
      codeWeight q p pow2r inC x + codeWeight q p pow2r inC (x ^^^ (1 <<< i)) = D) ∧
    (microDir2 = 2 * R * (q - p) * microVar) ∧
    ((R * (q - p)) * (p * pow2r) < (R * (q - p)) * D) ∧
    (pow2r = 2 -> D = 2 * q) := by
  intro W D R cardC microMean microVar microDir2
  have hqp : 0 < q - p := by omega
  have hpr : 0 < p * pow2r := by nlinarith
  have hW : 0 < W := by simp only [W]; omega
  have hD : 0 < D := by simp only [D]; omega
  have hg : ∀ x, x < 2 ^ n → signedSubcodeInd inC inC0 x * signedSubcodeInd inC inC0 x = if inC x then 1 else 0 := by
    intro x hx
    unfold signedSubcodeInd
    by_cases h0 : inC0 x = true
    · simp [h0, hsub x hx h0]
    · by_cases hc : inC x = true <;> simp [h0, hc]
  have hwg : ∀ x, x < 2 ^ n → codeWeight q p pow2r inC x * signedSubcodeInd inC inC0 x = W * signedSubcodeInd inC inC0 x := by
    intro x hx
    unfold signedSubcodeInd codeWeight
    by_cases h0 : inC0 x = true
    · simp [h0, hsub x hx h0, W]
    · by_cases hc : inC x = true <;> simp [h0, hc, W]
  have hmean : microMean = 0 := by
    simp only [microMean]
    rw [pe_sumRange_congr _ _ (fun x => W * signedSubcodeInd inC inC0 x) hwg, pe_sumRange_mul, hbal]; simp
  have hvar : microVar = W * cardC := by
    simp only [microVar, cardC]
    have : ∀ x, x < 2 ^ n → codeWeight q p pow2r inC x * (signedSubcodeInd inC inC0 x * signedSubcodeInd inC inC0 x) = W * (if inC x then 1 else 0) := by
      intro x hx
      rw [hg x hx]
      unfold codeWeight
      by_cases hc : inC x = true <;> simp [hc, W]
    rw [pe_sumRange_congr _ _ _ this, pe_sumRange_mul]
  have hpair : ∀ x i, x < 2 ^ n -> i < n -> inC x = true ->
      codeWeight q p pow2r inC x + codeWeight q p pow2r inC (x ^^^ (1 <<< i)) = D := by
    intro x i hx hi hc
    have := hdist x i hx hi hc
    unfold codeWeight
    simp [hc, this, D, W]; ring
  -- per-coordinate
  have hcoord : ∀ k, k < n → sumRange (2 ^ n) (fun x =>
        let y := x ^^^ (1 <<< k)
        let d := signedSubcodeInd inC inC0 x - signedSubcodeInd inC inC0 y
        codeWeight q p pow2r inC x * codeWeight q p pow2r inC y * (d * d)) = 2 * (q - p) * microVar := by
    intro k hk
    have hlt : ∀ x, x < 2 ^ n → (x ^^^ (1 <<< k)) < 2 ^ n := by
      intro x hx
      rw [Nat.one_shiftLeft]
      exact Nat.xor_lt_two_pow hx (Nat.pow_lt_pow_right (by norm_num) hk)
    have hinv : ∀ x, (x ^^^ (1 <<< k)) ^^^ (1 <<< k) = x := by intro x; simp
    have hpt : ∀ x, x < 2 ^ n →
        (let y := x ^^^ (1 <<< k)
         let d := signedSubcodeInd inC inC0 x - signedSubcodeInd inC inC0 y
         codeWeight q p pow2r inC x * codeWeight q p pow2r inC y * (d * d)) =
        (q - p) * (W * ((if inC x then 1 else 0 : ℕ) : ℤ)) + (q - p) * (W * ((if inC (x ^^^ (1 <<< k)) then 1 else 0 : ℕ) : ℤ)) := by
      intro x hx
      dsimp only
      obtain ⟨y, hyd⟩ : ∃ y, y = x ^^^ (1 <<< k) := ⟨_, rfl⟩
      rw [← hyd]
      have hy : y < 2 ^ n := by rw [hyd]; exact hlt x hx
      have hgx := hg x hx
      have hgy := hg _ hy
      by_cases hc : inC x = true
      · have hcy : inC y = false := by rw [hyd]; exact hdist x k hx hk hc
        have h0y : inC0 y = false := by
          by_contra h; simp at h; rw [hsub y hy h] at hcy; exact absurd hcy (by simp)
        have gy : signedSubcodeInd inC inC0 y = 0 := by unfold signedSubcodeInd; simp [h0y, hcy]
        have gx2 := hgx; simp [hc] at gx2
        simp only [gy, sub_zero, gx2]
        unfold codeWeight; simp [hc, hcy, W]
        ring
      · have hcx : inC x = false := by simpa using hc
        have h0x : inC0 x = false := by
          by_contra h; simp at h; rw [hsub x hx h] at hcx; exact absurd hcx (by simp)
        have gx : signedSubcodeInd inC inC0 x = 0 := by unfold signedSubcodeInd; simp [h0x, hcx]
        by_cases hcy : inC y = true
        · have gy2 := hgy; simp [hcy] at gy2
          simp only [gx, zero_sub, neg_mul_neg]
          rw [show signedSubcodeInd inC inC0 y * signedSubcodeInd inC inC0 y = 1 from gy2]
          unfold codeWeight; simp [hcx, hcy, hc, W]
        · have hcy' : inC y = false := by simpa using hcy
          have h0y : inC0 y = false := by
            by_contra h; simp at h; rw [hsub y hy h] at hcy'; exact absurd hcy' (by simp)
          have gy : signedSubcodeInd inC inC0 y = 0 := by unfold signedSubcodeInd; simp [h0y, hcy']
          simp only [gx, gy]
          simp [hcx, hcy']
    rw [pe_sumRange_congr _ _ _ hpt, pe_sumRange_add]
    have hx := pe_sumRange_xor n k hk (fun x => (q - p) * (W * ((if inC x then 1 else 0 : ℕ) : ℤ)))
    have hc : (sumRange (2 ^ n) fun x => ((if inC x then 1 else 0 : ℕ) : ℤ)) = cardC := by
      simp only [cardC]; apply pe_sumRange_congr; intro x _; split_ifs <;> simp
    rw [hx, pe_sumRange_mul, pe_sumRange_mul, hvar, hc]
    ring
  have hpre : ∀ j, j ≤ n → microCodeDir2Prefix n rho q p pow2r inC inC0 j = totalRateSum rho j * (2 * (q - p) * microVar) := by
    intro j
    induction j with
    | zero => intro _; simp [microCodeDir2Prefix, totalRateSum]
    | succ j ih =>
      intro hj
      rw [microCodeDir2Prefix, ih (by omega), hcoord j (by omega), totalRateSum]
      ring
  refine ⟨hW, hD, hmean, hvar, hpair, ?_, ?_, ?_⟩
  · show microCodeDir2Prefix n rho q p pow2r inC inC0 n = _
    rw [hpre n le_rfl]; show R * _ = _; ring
  · have : 0 < R * (q - p) := mul_pos hR hqp
    have h2 : p * pow2r < D := by simp only [D]; omega
    exact mul_lt_mul_of_pos_left h2 this
  · intro h
    simp only [D, h]; ring
