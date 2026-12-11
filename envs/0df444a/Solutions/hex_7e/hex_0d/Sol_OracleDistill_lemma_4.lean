-- Prove2me | solution 1 for OracleDistill.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T13:13:41.129518+00:00
-- url     : https://prove2.me/submissions/c9e07c05-b0c0-400e-ae80-fabfb028f90c

import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

set_option autoImplicit false

open Finset OracleDistill

private noncomputable def mass (n : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  p ^ k * (1 - p) ^ (n - k) * (n.choose k : ℝ)

private theorem sum_mass (n : ℕ) (p : ℝ) : ∑ k ∈ range (n + 1), mass n p k = 1 := by
  have h := (add_pow p (1 - p) n).symm
  rw [show p + (1 - p) = 1 by ring, one_pow] at h
  exact h

private theorem mass_step (n k : ℕ) (p : ℝ) (hk : k < n) :
    ((k : ℝ) + 1) * (1 - p) * mass n p (k + 1) =
      ((n : ℝ) - k) * p * mass n p k := by
  have hc := congrArg (fun a : ℕ => (a : ℝ)) (Nat.choose_succ_right_eq n k)
  push_cast [Nat.cast_sub hk.le] at hc
  have hs : n - k = n - (k + 1) + 1 := by omega
  unfold mass
  rw [pow_succ p k, hs, pow_succ (1 - p)]
  calc
    _ = ((n.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) *
        (p ^ k * p * (1 - p) ^ (n - (k + 1)) * (1 - p)) := by ring
    _ = _ := by rw [hc]; ring

-- At p = w/n, the masses increase up to w and decrease thereafter.
private theorem mass_mode {n w : ℕ} (hw : w < n) (k : ℕ) (hk : k ≤ n) :
    mass n ((w : ℝ) / n) k ≤ mass n ((w : ℝ) / n) w := by
  let p := (w : ℝ) / n
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hp1 : p < 1 := (div_lt_one hn).2 (by exact_mod_cast hw)
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hpw : p * n = w := div_mul_cancel₀ _ hn.ne.symm
  have hsign (i : ℕ) : 0 ≤ mass n p i := by unfold mass; positivity
  have up : MonotoneOn (mass n p) (Set.Iic w) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Iic
    intro i _ _ hi
    change i + 1 ≤ w at hi
    change mass n p i ≤ mass n p (i + 1)
    have hcoef : ((i : ℝ) + 1) * (1 - p) ≤ ((n : ℝ) - i) * p := by
      have hcast : (i : ℝ) + 1 ≤ w := by exact_mod_cast hi
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (hsign i)
    rw [← mass_step n i p (by omega)] at hmul
    exact le_of_mul_le_mul_left hmul (by positivity)
  have down : AntitoneOn (mass n p) (Set.Icc w n) := by
    apply antitoneOn_of_succ_le Set.ordConnected_Icc
    intro i _ hi hj
    change w ≤ i ∧ i ≤ n at hi
    change w ≤ i + 1 ∧ i + 1 ≤ n at hj
    change mass n p (i + 1) ≤ mass n p i
    have hcoef : ((n : ℝ) - i) * p ≤ ((i : ℝ) + 1) * (1 - p) := by
      have hcast : (w : ℝ) ≤ i := by exact_mod_cast hi.1
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hcoef (hsign i)
    rw [← mass_step n i p (by omega)] at hmul
    exact le_of_mul_le_mul_left hmul (by positivity)
  by_cases h : k ≤ w
  · exact up h (le_refl w) h
  · exact down ⟨le_rfl, hw.le⟩ ⟨by omega, hk⟩ (by omega)

private theorem log_entropy_power (n : ℕ) (p : ℝ) :
    Real.log ((2 : ℝ) ^ ((n : ℝ) * H2 p)) = (n : ℝ) * Real.binEntropy p := by
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2), H2]
  field_simp [ne_of_gt (Real.log_pos (by norm_num : (1 : ℝ) < 2))]

private theorem log_weight (n k : ℕ) {p : ℝ} (hp : 0 < p) (hq : 0 < 1 - p) (hk : k ≤ n) :
    Real.log (p ^ k * (1 - p) ^ (n - k)) =
      (k : ℝ) * Real.log p + ((n : ℝ) - k) * Real.log (1 - p) := by
  rw [Real.log_mul (by positivity : p ^ k ≠ 0) (by positivity : (1 - p) ^ (n - k) ≠ 0),
    Real.log_pow, Real.log_pow, Nat.cast_sub hk]

private theorem choose_lower (n : ℕ) (hn : (0 : ℝ) < n) (w : ℕ) (hw : w ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) * H2 ((w : ℝ) / n)) / (n + 1) ≤ (n.choose w : ℝ) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [H2]
    exact inv_le_one_of_one_le₀ (by linarith)
  rcases eq_or_lt_of_le hw with rfl | hlt
  · simp [H2, hn.ne.symm]
    exact inv_le_one_of_one_le₀ (by linarith)
  let p := (w : ℝ) / n
  have hp : 0 < p := div_pos (by exact_mod_cast (Nat.pos_of_ne_zero hw0)) hn
  have hq : 0 < 1 - p := sub_pos.mpr ((div_lt_one hn).2 (by exact_mod_cast hlt))
  have hpn : (n : ℝ) * p = w := by dsimp [p]; field_simp
  let E := (2 : ℝ) ^ ((n : ℝ) * H2 p)
  have hE : 0 < E := by dsimp [E]; positivity
  have heq : p ^ w * (1 - p) ^ (n - w) = E⁻¹ := by
    apply Real.log_injOn_pos (show 0 < p ^ w * (1 - p) ^ (n - w) by positivity)
      (inv_pos.mpr hE)
    change Real.log (p ^ w * (1 - p) ^ (n - w)) =
      Real.log (((2 : ℝ) ^ ((n : ℝ) * H2 p))⁻¹)
    rw [log_weight n w hp hq hw, Real.log_inv, log_entropy_power, Real.binEntropy,
      Real.log_inv, Real.log_inv]
    linarith only [congrArg (fun x : ℝ => x * (Real.log p - Real.log (1 - p))) hpn]
  have hsum : (1 : ℝ) ≤ ((n : ℝ) + 1) * mass n p w := by
    calc
      1 = ∑ i ∈ range (n + 1), mass n p i := (sum_mass n p).symm
      _ ≤ ∑ _i ∈ range (n + 1), mass n p w :=
        sum_le_sum fun i hi => mass_mode hlt i (by simpa using mem_range.mp hi)
      _ = _ := by simp [nsmul_eq_mul]
  change E / ((n : ℝ) + 1) ≤ _
  rw [mass, heq] at hsum
  apply (div_le_iff₀ (by positivity)).2
  have hc := mul_le_mul_of_nonneg_left hsum hE.le
  rw [mul_one] at hc
  convert hc using 1
  field_simp [hE.ne.symm]

private theorem ball_upper (n : ℕ) (hn : (0 : ℝ) < n) (p : ℝ) (hp : 0 < p)
    (hh : p ≤ 1 / 2) (r : ℕ) (hr : (r : ℝ) ≤ p * n) :
    (Mr n r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 p) := by
  have hq : 0 < 1 - p := by linarith
  have hrn : r ≤ n := by exact_mod_cast (show (r : ℝ) ≤ n by nlinarith)
  let E := (2 : ℝ) ^ ((n : ℝ) * H2 p)
  have hE : 0 < E := by dsimp [E]; positivity
  have hlog := Real.log_le_log hp (show p ≤ 1 - p by linarith)
  have hsum : (Mr n r : ℝ) * E⁻¹ ≤ 1 := by
    rw [Mr, Nat.cast_sum, sum_mul]
    calc
      _ ≤ ∑ k ∈ range (r + 1), mass n p k := by
        apply sum_le_sum
        intro k hk
        have hkr : k ≤ r := by simpa using mem_range.mp hk
        have hkp : (k : ℝ) ≤ p * n := (by exact_mod_cast hkr : (k : ℝ) ≤ r).trans hr
        have hsign := mul_nonneg (show 0 ≤ (n : ℝ) * p - k by linarith [mul_comm p (n : ℝ)])
          (sub_nonneg.mpr hlog)
        have hweight : E⁻¹ ≤ p ^ k * (1 - p) ^ (n - k) := by
          change (((2 : ℝ) ^ ((n : ℝ) * H2 p))⁻¹) ≤ _
          rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_inv,
            log_entropy_power, log_weight n k hp hq (hkr.trans hrn), Real.binEntropy,
            Real.log_inv, Real.log_inv]
          linarith only [hsign]
        rw [mass, mul_comm (p ^ k * _)]
        exact mul_le_mul_of_nonneg_left hweight (by positivity)
      _ ≤ ∑ k ∈ range (n + 1), mass n p k := by
        apply sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hrn))
        intro k _ _
        unfold mass
        positivity
      _ = 1 := sum_mass n p
  exact (div_le_one hE).mp (by simpa [div_eq_mul_inv] using hsum)

theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ w : ℕ, w ≤ n →
      (2 : ℝ) ^ ((n : ℝ) * H2 ((w : ℝ) / n)) / (n + 1) ≤ (n.choose w : ℝ)) ∧
    (∀ lam : ℝ, 0 < lam → lam ≤ 1 / 2 → ∀ r : ℕ, (r : ℝ) ≤ lam * n →
      (Mr n r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 lam)) ∧
    (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ (n : ℝ) / 2 →
      (2 : ℝ) ^ ((n : ℝ) * H2 ((r : ℝ) / n)) / (n + 1) ≤ (n.choose r : ℝ) ∧
      (n.choose r : ℝ) ≤ (Mr n r : ℝ) ∧
      (Mr n r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * H2 ((r : ℝ) / n))) ∧
    (∀ r : ℕ, r ≤ n → (Mr n r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * Hbar ((r : ℝ) / n))) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have at_radius (r : ℕ) (hr : 0 < r) (hh : (r : ℝ) / n ≤ 1 / 2) :=
    ball_upper n hnR ((r : ℝ) / n) (div_pos (by exact_mod_cast hr) hnR) hh r
      (div_mul_cancel₀ (r : ℝ) hnR.ne.symm).symm.le
  refine ⟨choose_lower n hnR, ball_upper n hnR, ?_, ?_⟩
  · intro r hr hh
    have hrn : r ≤ n := by exact_mod_cast (show (r : ℝ) ≤ n by linarith)
    refine ⟨choose_lower n hnR r hrn, ?_, at_radius r hr ((div_le_iff₀ hnR).2 (by linarith))⟩
    exact_mod_cast (single_le_sum (f := fun k => n.choose k) (fun _ _ => Nat.zero_le _) (by simp) :
      n.choose r ≤ ∑ k ∈ range (r + 1), n.choose k)
  · intro r hrn
    rcases eq_or_ne r 0 with rfl | hr0
    · norm_num [Mr, Hbar, H2]
    by_cases hh : (r : ℝ) / n ≤ 1 / 2
    · rw [Hbar, min_eq_left hh]
      exact at_radius r (Nat.pos_of_ne_zero hr0) hh
    rw [Hbar, min_eq_right (le_of_not_ge hh)]
    have hhalf : H2 (1 / 2) = 1 := by
      rw [H2, one_div, Real.binEntropy_two_inv, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
    rw [hhalf, mul_one, Real.rpow_natCast]
    exact_mod_cast (calc
      Mr n r ≤ ∑ k ∈ range (n + 1), n.choose k :=
        sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hrn)) (fun _ _ _ => Nat.zero_le _)
      _ = 2 ^ n := Nat.sum_range_choose n)
