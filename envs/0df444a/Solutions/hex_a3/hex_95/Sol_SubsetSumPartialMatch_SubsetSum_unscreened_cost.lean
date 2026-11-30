-- Prove2me | solution 1 for SubsetSumPartialMatch.SubsetSum.unscreened_cost
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:42:27.777479+00:00
-- url     : https://prove2.me/submissions/0776c561-b74d-46dc-8f0d-6a114b0a0850

import Mathlib
import Definitions.hex_73.hex_93.Def_SubsetSumPartialMatch_SubsetSum_Reduction

namespace SubsetSumPartialMatch.SubsetSum
open Finset

lemma binEntropy_eq_real (s : ℝ) : binEntropy s = Real.binEntropy s / Real.log 2 := by
  unfold binEntropy hgen xlog2 Real.binEntropy
  simp only [Real.logb, Real.log_one, Real.log_inv]
  ring

lemma binEntropy_nonneg' {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ binEntropy s := by
  rw [binEntropy_eq_real]
  exact div_nonneg (Real.binEntropy_nonneg h0 h1) (Real.log_nonneg (by norm_num))

lemma binEntropy_le_one' (s : ℝ) : binEntropy s ≤ 1 := by
  rw [binEntropy_eq_real, div_le_one (Real.log_pos (by norm_num))]
  exact Real.binEntropy_le_log_two

/-- `C(m, w) ≤ 2^{m h(w/m)}`. -/
lemma choose_le_two_pow_entropy (m w : ℕ) (hw : w ≤ m) (hm : 0 < m) :
    (m.choose w : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * binEntropy ((w : ℝ) / m)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rcases Nat.eq_zero_or_pos w with rfl | hw0
  · simp [binEntropy_eq_real]
  rcases eq_or_lt_of_le hw with rfl | hwm
  · simp [div_self hmR.ne', binEntropy_eq_real]
  set p : ℝ := (w : ℝ) / m with hp
  have hp0 : 0 < p := by rw [hp]; exact div_pos (by exact_mod_cast hw0) hmR
  have hp1 : p < 1 := by rw [hp, div_lt_one hmR]; exact_mod_cast hwm
  have hq0 : 0 < 1 - p := by linarith
  -- binomial theorem
  have hsum : ∑ k ∈ range (m + 1), p ^ k * (1 - p) ^ (m - k) * (m.choose k : ℝ) = 1 := by
    rw [← add_pow]; simp
  have hterm : p ^ w * (1 - p) ^ (m - w) * (m.choose w : ℝ) ≤ 1 := by
    have := single_le_sum (s := range (m + 1))
      (f := fun k => p ^ k * (1 - p) ^ (m - k) * (m.choose k : ℝ))
      (fun k _ => by positivity) (mem_range.2 (by omega : w < m + 1))
    linarith
  have hprod : p ^ w * (1 - p) ^ (m - w) =
      Real.exp (-((m : ℝ) * Real.binEntropy p)) := by
    have hwR : (w : ℝ) = m * p := by rw [hp]; field_simp
    have hmw : ((m - w : ℕ) : ℝ) = m * (1 - p) := by
      rw [Nat.cast_sub hw, hwR]; ring
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, hwR, hmw,
      Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hq0, ← Real.exp_add]
    congr 1
    unfold Real.binEntropy
    rw [Real.log_inv, Real.log_inv]; ring
  rw [hprod] at hterm
  have hexp := Real.exp_pos (-((m : ℝ) * Real.binEntropy p))
  have : (m.choose w : ℝ) ≤ Real.exp ((m : ℝ) * Real.binEntropy p) := by
    rw [mul_comm] at hterm
    have := (le_div_iff₀ hexp).2 (by linarith : (m.choose w : ℝ) * Real.exp (-((m : ℝ) * Real.binEntropy p)) ≤ 1)
    rwa [Real.exp_neg, one_div, inv_inv] at this
  calc (m.choose w : ℝ) ≤ Real.exp ((m : ℝ) * Real.binEntropy p) := this
    _ = (2 : ℝ) ^ ((m : ℝ) * binEntropy p) := by
      rw [Real.rpow_def_of_pos (by norm_num), binEntropy_eq_real]
      congr 1
      field_simp

lemma prod_two_one {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    ∏ i, (if p i then (2 : ℕ) else 1) = 2 ^ (univ.filter p).card := by
  rw [prod_ite, prod_const, prod_const_one, mul_one]

lemma leftList_card_le (n ℓ : ℕ) : (leftList n ℓ).card ≤ 2 ^ (n / 3 + ℓ) := by
  unfold leftList
  rw [Fintype.card_piFinset]
  have : ∀ i : Fin n, ((if i.val < n / 3 + ℓ then ({0, 1} : Finset ℤ) else {0}).card) =
      if i.val < n / 3 + ℓ then 2 else 1 := fun i => by split_ifs <;> simp
  rw [Fintype.prod_congr _ _ this, prod_two_one]
  apply Nat.pow_le_pow_right (by norm_num)
  have := Fin.card_filter_val_lt (n := n) (m := n / 3 + ℓ)
  rw [this]; omega


/-- Decoding a right vector from its prefix support and a sign/bit pattern. -/
def rdecode (n ℓ : ℕ) (S : Finset (Fin n)) (f : Fin n → Bool) : Fin n → ℤ := fun i =>
  if i.val < n / 3 then (if i ∈ S then (if f i then 1 else -1) else 0)
  else if i.val < n / 3 + ℓ then 0 else (if f i then 1 else 0)

lemma rightList_card_le (n ℓ w : ℕ) :
    (rightList n ℓ w).card ≤ (n / 3).choose w * 2 ^ w * 2 ^ (n - min n (n / 3 + ℓ)) := by
  classical
  set Pre := univ.filter fun i : Fin n => i.val < n / 3 with hPre
  set Out := univ.filter fun i : Fin n => ¬ i.val < n / 3 + ℓ with hOut
  let G : Finset (Fin n) → Finset (Fin n → Bool) := fun S =>
    Fintype.piFinset fun i => if i ∈ S ∪ Out then ({false, true} : Finset Bool) else {false}
  have hsub : rightList n ℓ w ⊆ (powersetCard w Pre).biUnion fun S => (G S).image (rdecode n ℓ S) := by
    intro b hb
    unfold rightList at hb
    rw [mem_filter, Fintype.mem_piFinset] at hb
    obtain ⟨hbv, hbw⟩ := hb
    rw [mem_biUnion]
    refine ⟨univ.filter fun i : Fin n => i.val < n / 3 ∧ b i ≠ 0, ?_, ?_⟩
    · rw [mem_powersetCard]
      refine ⟨?_, hbw⟩
      intro i hi; simp only [mem_filter, mem_univ, true_and, hPre] at hi ⊢; exact hi.1
    · rw [mem_image]
      refine ⟨fun i => decide (b i = 1), ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i ∈ (univ.filter fun i : Fin n => i.val < n / 3 ∧ b i ≠ 0) ∪ Out
        · rw [if_pos hi]; simp; tauto
        · rw [if_neg hi]
          simp only [mem_union, mem_filter, mem_univ, true_and, hOut, not_or, not_and,
            not_not] at hi
          have := hbv i
          simp only [mem_singleton, decide_eq_false_iff_not]
          by_cases h1 : i.val < n / 3
          · rw [hi.1 h1]; norm_num
          · rw [if_neg h1, if_pos hi.2] at this
            rw [mem_singleton.1 this]; norm_num
      · funext i
        have := hbv i
        simp only [rdecode, mem_filter, mem_univ, true_and]
        by_cases h1 : i.val < n / 3
        · rw [if_pos h1] at this ⊢
          simp only [mem_insert, mem_singleton] at this
          rcases this with h | h | h <;> simp [h, h1]
        · rw [if_neg h1] at this ⊢
          by_cases h2 : i.val < n / 3 + ℓ
          · rw [if_pos h2] at this ⊢; rw [mem_singleton.1 this]
          · rw [if_neg h2] at this ⊢
            simp only [mem_insert, mem_singleton] at this
            rcases this with h | h <;> simp [h]
  have hG : ∀ S ∈ powersetCard w Pre, ((G S).image (rdecode n ℓ S)).card ≤ 2 ^ (w + Out.card) := by
    intro S hS
    rw [mem_powersetCard] at hS
    refine card_image_le.trans ?_
    simp only [G]
    rw [Fintype.card_piFinset]
    have : ∀ i : Fin n, ((if i ∈ S ∪ Out then ({false, true} : Finset Bool) else {false}).card) =
        if i ∈ S ∪ Out then 2 else 1 := fun i => by split_ifs <;> simp
    rw [Fintype.prod_congr _ _ this, prod_two_one]
    apply Nat.pow_le_pow_right (by norm_num)
    have : univ.filter (fun i => i ∈ S ∪ Out) = S ∪ Out := by ext; simp
    rw [this, ← hS.2]; exact card_union_le _ _
  have hOutc : Out.card = n - min n (n / 3 + ℓ) := by
    have h1 := Fin.card_filter_val_lt (n := n) (m := n / 3 + ℓ)
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (fun i : Fin n => i.val < n / 3 + ℓ)
    simp only [card_univ, Fintype.card_fin] at h2
    rw [hOut]
    have : (univ.filter fun i : Fin n => (i : ℕ) < n / 3 + ℓ).card = min n (n / 3 + ℓ) := h1
    omega
  have hPrec : Pre.card = n / 3 := by
    have := Fin.card_filter_val_lt (n := n) (m := n / 3); rw [hPre, this]; omega
  calc (rightList n ℓ w).card ≤ _ := card_le_card hsub
    _ ≤ ∑ S ∈ powersetCard w Pre, ((G S).image (rdecode n ℓ S)).card := card_biUnion_le
    _ ≤ ∑ S ∈ powersetCard w Pre, 2 ^ (w + Out.card) := sum_le_sum hG
    _ = (n / 3).choose w * 2 ^ w * 2 ^ (n - min n (n / 3 + ℓ)) := by
      rw [sum_const, card_powersetCard, hPrec, smul_eq_mul, pow_add, hOutc, mul_assoc]


lemma two_rpow_nat (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k : ℝ) := by
  rw [Real.rpow_natCast]; push_cast; rfl

end SubsetSumPartialMatch.SubsetSum

open SubsetSumPartialMatch.SubsetSum in
theorem solution :
    ∃ K : ℝ, ∀ l r ξ ε : ℝ, 0 ≤ l → 0 ≤ r → 0 < ξ → l + r ≤ 1 / 2 - 2 * ξ → 0 < ε →
      ∀ n w : ℕ, 6 ∣ n → 0 < n → w ≤ n / 6 →
        pmCost n l r ε (density n w)
            ((leftList n (splitPoint n l r (density n w))).card : ℝ)
            ((rightList n (splitPoint n l r (density n w)) w).card : ℝ) ≤
          (2 : ℝ) ^ ((n : ℝ) / 2 + (1 - ξ) * n / 3 + 2 * ε * n / 3 + K) := by
  refine ⟨3, fun l r ξ ε hl hr hξ hlr hε n w hn hpos hw => ?_⟩
  obtain ⟨k, rfl⟩ := hn
  have hm3 : 6 * k / 3 = 2 * k := by omega
  have hk6 : 6 * k / 6 = k := by omega
  have hkpos : 0 < k := by omega
  rw [hk6] at hw
  set m : ℕ := 2 * k with hmdef
  have hmR : ((6 * k : ℕ) : ℝ) = 3 * (m : ℝ) := by rw [hmdef]; push_cast; ring
  have hmpos : (0 : ℝ) < m := by rw [hmdef]; positivity
  set s := density (6 * k) w with hsdef
  have hs : s = (w : ℝ) / m := by
    rw [hsdef, density, hmR]; field_simp
  have hwR : (w : ℝ) ≤ m / 2 := by
    have : (w : ℝ) ≤ k := by exact_mod_cast hw
    rw [hmdef]; push_cast; linarith
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have hs1 : s ≤ 1 / 2 := by
    rw [hs, div_le_iff₀ hmpos]; linarith
  have hwsm : (w : ℝ) = s * m := by rw [hs]; field_simp
  set h := binEntropy s with hhdef
  have hh0 : 0 ≤ h := binEntropy_nonneg' hs0 (by linarith)
  have hh1 : h ≤ 1 := binEntropy_le_one' s
  set E := 1 + h + s - 2 * (l - r) * (1 - s) with hE
  have hlr' : l - r ≤ 1 / 2 := by linarith
  have hrl' : r - l ≤ 1 / 2 := by linarith
  have hE0 : 0 ≤ E := by
    rw [hE]; nlinarith [mul_le_mul_of_nonneg_right hlr' (by linarith : (0:ℝ) ≤ 1 - s)]
  have hE3 : E ≤ 3 := by
    rw [hE]; nlinarith [mul_le_mul_of_nonneg_right hrl' (by linarith : (0:ℝ) ≤ 1 - s)]
  set ℓ := splitPoint (6 * k) l r s with hℓdef
  have hn6 : ((6 * k : ℕ) : ℝ) / 6 = (m : ℝ) / 2 := by rw [hmR]; ring
  have hℓeq : ℓ = 2 * ⌊(m : ℝ) / 2 * E / 2⌋₊ := by
    rw [hℓdef, splitPoint, hn6]
  have hX0 : 0 ≤ (m : ℝ) / 2 * E / 2 := by positivity
  have hℓle : (ℓ : ℝ) ≤ (m : ℝ) / 2 * E := by
    rw [hℓeq]; push_cast
    have := Nat.floor_le hX0; linarith
  have hℓge : (m : ℝ) / 2 * E - 2 < ℓ := by
    rw [hℓeq]; push_cast
    have := Nat.lt_floor_add_one ((m : ℝ) / 2 * E / 2); linarith
  have hℓm : ℓ ≤ 2 * m := by
    have : (ℓ : ℝ) ≤ 2 * m := by nlinarith
    exact_mod_cast this
  -- card bounds
  have hNL : ((leftList (6 * k) ℓ).card : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) + ℓ) := by
    have := leftList_card_le (6 * k) ℓ
    rw [hm3] at this
    have h2 : ((leftList (6 * k) ℓ).card : ℝ) ≤ ((2 ^ (m + ℓ) : ℕ) : ℝ) := by exact_mod_cast this
    rw [two_rpow_nat] at h2; push_cast at h2; exact h2
  have hNR : ((rightList (6 * k) ℓ w).card : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) * h + w + (2 * m - ℓ)) := by
    have h1 := rightList_card_le (6 * k) ℓ w
    rw [hm3] at h1
    have hmin : min (6 * k) (m + ℓ) = m + ℓ := by omega
    rw [hmin] at h1
    have h2 : ((rightList (6 * k) ℓ w).card : ℝ) ≤
        (m.choose w : ℝ) * ((2 ^ w : ℕ) : ℝ) * ((2 ^ (6 * k - (m + ℓ)) : ℕ) : ℝ) := by
      exact_mod_cast h1
    rw [two_rpow_nat, two_rpow_nat] at h2
    have hsub : ((6 * k - (m + ℓ) : ℕ) : ℝ) = 2 * m - ℓ := by
      rw [Nat.cast_sub (by omega)]; push_cast; rw [hmdef]; push_cast; ring
    rw [hsub] at h2
    have hch := choose_le_two_pow_entropy m w (by omega) (by omega)
    rw [← hs] at hch
    calc ((rightList (6 * k) ℓ w).card : ℝ) ≤ _ := h2
      _ ≤ (2 : ℝ) ^ ((m : ℝ) * h) * (2 : ℝ) ^ (w : ℝ) * (2 : ℝ) ^ ((2 : ℝ) * m - ℓ) := by
        gcongr
      _ = _ := by rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  -- key inequality
  have hD : (1 - s) * (l + r) + 2 * (1 - s) * ε + (h + s) / 2 ≤ 1 - ξ + 2 * ε := by
    have a1 : (1 - s) * (l + r) ≤ (1 - s) * (1 / 2 - 2 * ξ) :=
      mul_le_mul_of_nonneg_left hlr (by linarith)
    nlinarith [mul_nonneg hs0 hε.le, mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 2 - s) hξ.le]
  have hD' := mul_le_mul_of_nonneg_left hD hmpos.le
  set X : ℝ := ((6 * k : ℕ) : ℝ) / 2 + (1 - ξ) * ((6 * k : ℕ) : ℝ) / 3 +
    2 * ε * ((6 * k : ℕ) : ℝ) / 3 with hXdef
  have hXm : X = 3 * m / 2 + (1 - ξ) * m + 2 * ε * m := by rw [hXdef, hmR]; ring
  have hpad : paddedLength (6 * k) s = (2 - 2 * s) * m := by
    rw [paddedLength, hmR]; ring
  have e1 : (l + ε) * paddedLength (6 * k) s + ((m : ℝ) + ℓ) ≤ X + 2 := by
    rw [hpad, hXm]
    have : (l + ε) * ((2 - 2 * s) * m) + (m + m / 2 * E) =
        m * ((1 - s) * (l + r) + 2 * (1 - s) * ε + (h + s) / 2) + 3 * m / 2 := by
      rw [hE]; ring
    linarith
  have e2 : (r + ε) * paddedLength (6 * k) s + ((m : ℝ) * h + w + (2 * m - ℓ)) ≤ X + 2 := by
    rw [hpad, hXm, hwsm]
    have : (r + ε) * ((2 - 2 * s) * m) + (m * h + s * m + (2 * m - (m / 2 * E - 2))) =
        m * ((1 - s) * (l + r) + 2 * (1 - s) * ε + (h + s) / 2) + 3 * m / 2 + 2 := by
      rw [hE]; ring
    linarith
  unfold pmCost
  calc (2 : ℝ) ^ ((l + ε) * paddedLength (6 * k) s) * ((leftList (6 * k) ℓ).card : ℝ) +
        (2 : ℝ) ^ ((r + ε) * paddedLength (6 * k) s) * ((rightList (6 * k) ℓ w).card : ℝ)
      ≤ (2 : ℝ) ^ ((l + ε) * paddedLength (6 * k) s) * (2 : ℝ) ^ ((m : ℝ) + ℓ) +
        (2 : ℝ) ^ ((r + ε) * paddedLength (6 * k) s) *
          (2 : ℝ) ^ ((m : ℝ) * h + w + (2 * m - ℓ)) := by gcongr
    _ = (2 : ℝ) ^ ((l + ε) * paddedLength (6 * k) s + ((m : ℝ) + ℓ)) +
        (2 : ℝ) ^ ((r + ε) * paddedLength (6 * k) s + ((m : ℝ) * h + w + (2 * m - ℓ))) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ (X + 2) + (2 : ℝ) ^ (X + 2) := by
      gcongr <;> first | norm_num | assumption
    _ = (2 : ℝ) ^ (X + 3) := by
      rw [show X + 3 = (X + 2) + 1 by ring, Real.rpow_add (by norm_num : (0:ℝ) < 2) (X + 2) 1,
        Real.rpow_one]; ring
