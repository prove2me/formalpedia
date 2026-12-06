-- Prove2me | solution 1 for RamanujanNotebooks.entry_16_17
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-12-06T02:59:15.470006+00:00
-- url     : https://prove2.me/submissions/6fc1b212-8de6-4df3-b47b-4a6673917ad6

import Mathlib
import Definitions.hex_1e.hex_a5.Def_RamanujanNotebooks_shared_qPoch
import Definitions.hex_ba.hex_dc.Def_RamanujanNotebooks_shared_qPochInf
import Theorems.hex_e2.hex_24.Thm_MathlibGap_hasSum_cauchy_qBinomial

-- vendored from Solutions.Lib.QPoch
section Solutions_Lib_QPoch

/-! Shared helpers (QPoch). `import Solutions.Lib.QPoch`, then `open P2mLib.QPoch`;
`p2m check` and `p2m verify` inline this file before submitting. -/

-- extracted from Sol_MathlibGap_hasSum_cauchy_qBinomial.lean by `p2m lib extract`
noncomputable section

open RamanujanNotebooks Filter Topology

namespace P2mLib.QPoch

theorem rn_prod_one_add_le_exp (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + x j) ≤ Real.exp (∑ j ∈ Finset.range n, x j) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun j _ => by linarith [hx j]) fun j _ => by
    linarith [Real.add_one_le_exp (x j)]

theorem rn_sum_geom_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (n : ℕ) :
    ∑ j ∈ Finset.range n, r ^ j ≤ 1 / (1 - r) := by
  have := (summable_geometric_of_lt_one h0 h1).sum_le_tsum (Finset.range n) (fun j _ => by positivity)
  rwa [tsum_geometric_of_lt_one h0 h1, ← one_div] at this

/-- `‖(a;p)_n‖ ≤ exp (‖a‖/(1-‖p‖))`. -/
theorem rn_norm_qPoch_le (a p : ℂ) (hp : ‖p‖ < 1) (n : ℕ) :
    ‖qPoch a p n‖ ≤ Real.exp (‖a‖ / (1 - ‖p‖)) := by
  unfold qPoch
  calc ‖∏ k ∈ Finset.range n, (1 - a * p ^ k)‖ ≤ ∏ k ∈ Finset.range n, (1 + ‖a‖ * ‖p‖ ^ k) := by
        refine (norm_prod _ _).le.trans (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_)
        calc ‖1 - a * p ^ k‖ ≤ ‖(1:ℂ)‖ + ‖a * p ^ k‖ := norm_sub_le _ _
          _ = 1 + ‖a‖ * ‖p‖ ^ k := by simp
    _ ≤ Real.exp (∑ k ∈ Finset.range n, ‖a‖ * ‖p‖ ^ k) :=
        rn_prod_one_add_le_exp (fun k => ‖a‖ * ‖p‖ ^ k) (fun k => by positivity) n
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        rw [← Finset.mul_sum, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (rn_sum_geom_le _ (norm_nonneg _) hp n) (norm_nonneg _)

theorem rn_multipliable (a p : ℂ) (hp : ‖p‖ < 1) :
    Multipliable fun k : ℕ => (1 - a * p ^ k : ℂ) := by
  simp_rw [sub_eq_add_neg]
  apply multipliable_one_add_of_summable
  simp only [norm_neg, norm_mul, norm_pow]
  exact (summable_geometric_of_lt_one (norm_nonneg _) hp).mul_left _

theorem rn_tendsto_qPoch (a p : ℂ) (hp : ‖p‖ < 1) :
    Filter.Tendsto (fun n => qPoch a p n) Filter.atTop (nhds (qPochInf a p)) :=
  (rn_multipliable a p hp).hasProd.tendsto_prod_nat

theorem rn_qPochInf_ne_zero (a p : ℂ) (hp : ‖p‖ < 1) (h : ∀ j : ℕ, 1 - a * p ^ j ≠ 0) :
    qPochInf a p ≠ 0 := by
  unfold qPochInf
  simp_rw [sub_eq_add_neg] at h ⊢
  refine tprod_one_add_ne_zero_of_summable (f := fun k : ℕ => -(a * p ^ k)) h ?_
  simp only [norm_neg, norm_mul, norm_pow]
  exact (summable_geometric_of_lt_one (norm_nonneg _) hp).mul_left _

/-- Lower bound `c ≤ ‖(a;p)_n‖` for a non-vanishing Pochhammer symbol. -/
theorem rn_qPoch_lower (a p : ℂ) (hp : ‖p‖ < 1) (h : ∀ j : ℕ, 1 - a * p ^ j ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ ‖qPoch a p n‖ := by
  have hL := rn_qPochInf_ne_zero a p hp h
  have hne : ∀ n, qPoch a p n ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.2 fun j _ => h j
  have ht : Filter.Tendsto (fun n => ‖(qPoch a p n)⁻¹‖) Filter.atTop (nhds ‖(qPochInf a p)⁻¹‖) :=
    ((rn_tendsto_qPoch a p hp).inv₀ hL).norm
  obtain ⟨M, hM⟩ := ht.bddAbove_range
  have hM0 : 0 < M + 1 := by
    have := hM ⟨0, rfl⟩
    have h2 : 0 < ‖(qPoch a p 0)⁻¹‖ := by simpa using hne 0
    linarith
  refine ⟨1 / (M + 1), by positivity, fun n => ?_⟩
  have := hM ⟨n, rfl⟩
  simp only [norm_inv] at this
  have hpos : 0 < ‖qPoch a p n‖ := norm_pos_iff.2 (hne n)
  rw [div_le_iff₀ hM0]
  have : 1 ≤ ‖qPoch a p n‖ * (M + 1) := by
    have h3 : ‖qPoch a p n‖⁻¹ * ‖qPoch a p n‖ = 1 := inv_mul_cancel₀ hpos.ne'
    nlinarith
  linarith

theorem rn_qPoch_succ' (a p : ℂ) (k : ℕ) : qPoch a p (k + 1) = (1 - a) * qPoch (p * a) p k := by
  unfold qPoch
  rw [Finset.prod_range_succ']
  simp only [pow_zero, mul_one, pow_succ]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  ring

end P2mLib.QPoch

end

end Solutions_Lib_QPoch

noncomputable section

open RamanujanNotebooks Filter Topology P2mLib.QPoch

section PartB
/-- Negative-index part of the bilateral term: `∏_{j=1}^k (B - p^j) / (A^k (p/A;p)_k Z^k)`;
it is `(A;p)_{-k}/(B;p)_{-k} Z^{-k}` and, unlike `rn1Term`, is a polynomial in `B`. -/
def rnN (A B p Z : ℂ) (k : ℕ) : ℂ :=
  (∏ j ∈ Finset.range k, (B - p ^ (j + 1))) / (A ^ k * qPoch (p / A) p k * Z ^ k)

def rnT (A B p Z : ℂ) : ℤ → ℂ
  | (n : ℕ) => qPoch A p n / qPoch B p n * Z ^ n
  | .negSucc m => rnN A B p Z (m + 1)

theorem rnT_nat (A B p Z : ℂ) (n : ℕ) : rnT A B p Z n = qPoch A p n / qPoch B p n * Z ^ n := rfl

theorem rnT_neg (A B p Z : ℂ) (k : ℕ) : rnT A B p Z (-(k : ℤ)) = rnN A B p Z k := by
  cases k with
  | zero => simp [rnT, rnN, qPoch]
  | succ j => 
    have : (-((j + 1 : ℕ) : ℤ)) = Int.negSucc j := by simp [Int.negSucc_eq]
    rw [this]; rfl

theorem rn_qPoch_succ (a p : ℂ) (n : ℕ) : qPoch a p (n + 1) = qPoch a p n * (1 - a * p ^ n) := by
  unfold qPoch; rw [Finset.prod_range_succ]

theorem rn_qPoch_zero (a p : ℂ) : qPoch a p 0 = 1 := by simp [qPoch]

theorem rn_qPoch_mul (b p : ℂ) (m : ℕ) :
    qPoch (p * b) p m * (1 - b) = qPoch b p m * (1 - b * p ^ m) := by
  induction m with
  | zero => simp [rn_qPoch_zero]
  | succ m ih =>
    rw [rn_qPoch_succ, rn_qPoch_succ]
    have : qPoch (p * b) p m * (1 - p * b * p ^ m) * (1 - b)
        = (qPoch (p * b) p m * (1 - b)) * (1 - p * b * p ^ m) := by ring
    rw [this, ih]; ring

theorem rn_prod_pb (b p : ℂ) (k : ℕ) :
    (∏ j ∈ Finset.range k, (p * b - p ^ (j + 1))) * (b - p ^ k)
      = p ^ k * (b - 1) * ∏ j ∈ Finset.range k, (b - p ^ (j + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    linear_combination (p * (b - p ^ (k + 1))) * ih

variable {A b p Z : ℂ}

/-- Three-term recurrence in the index: `t_{n+1} (1 - b p^n) = (1 - A p^n) Z t_n`. -/
theorem rnT_rec1 (hp0 : p ≠ 0) (hA : A ≠ 0) (hb : ∀ j : ℕ, 1 - b * p ^ j ≠ 0)
    (hA' : ∀ j : ℕ, 1 - p / A * p ^ j ≠ 0) (hZ : Z ≠ 0) (n : ℤ) :
    rnT A b p Z (n + 1) * (1 - b * p ^ n) = (1 - A * p ^ n) * Z * rnT A b p Z n := by
  have hq : ∀ m, qPoch b p m ≠ 0 := fun m => Finset.prod_ne_zero_iff.2 fun j _ => hb j
  have hq' : ∀ m, qPoch (p / A) p m ≠ 0 := fun m => Finset.prod_ne_zero_iff.2 fun j _ => hA' j
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · have : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [this, rnT_nat, rnT_nat, zpow_natCast, rn_qPoch_succ, rn_qPoch_succ]
    have h0 := hb m
    have := hq m
    have h5 : 1 - p ^ m * b ≠ 0 := by rw [mul_comm]; exact h0
    field_simp
    ring
  · cases m with
    | zero =>
      have : ((0:ℕ):ℤ) = 0 := rfl
      have e : -((0:ℕ):ℤ) = ((0:ℕ):ℤ) := rfl
      rw [e]
      have : ((0:ℕ):ℤ) + 1 = ((1:ℕ):ℤ) := rfl
      rw [this, rnT_nat, rnT_nat, zpow_natCast, rn_qPoch_succ, rn_qPoch_succ]
      have h0 := hb 0
      simp only [rn_qPoch_zero] at *
      have h5 : 1 - b ≠ 0 := by simpa using h0
      field_simp
    | succ k =>
      have e : -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) := by push_cast; ring
      rw [e, rnT_neg, rnT_neg]
      unfold rnN
      rw [zpow_neg, zpow_natCast, Finset.prod_range_succ, rn_qPoch_succ]
      have h1 := hq' k
      have h2 := hA' k
      have hpk : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp0
      have h3 : 1 - p / A * p ^ k = (A - p ^ (k + 1)) / A := by field_simp; ring
      have h4 : A - p ^ (k + 1) ≠ 0 := by
        intro h; apply h2; rw [h3, h]; simp
      rw [h3]
      field_simp
      ring

/-- `B → pB` relation: `t_n(pb) (1 - b p^n) = (1 - b) t_n(b)`. -/
theorem rnT_rec2 (hp0 : p ≠ 0) (hb : ∀ j : ℕ, 1 - b * p ^ j ≠ 0) (n : ℤ) :
    rnT A (p * b) p Z n * (1 - b * p ^ n) = (1 - b) * rnT A b p Z n := by
  have hq : ∀ m, qPoch b p m ≠ 0 := fun m => Finset.prod_ne_zero_iff.2 fun j _ => hb j
  have hq2 : ∀ m, qPoch (p * b) p m ≠ 0 := fun m => Finset.prod_ne_zero_iff.2 fun j _ => by
    have := hb (j + 1); rw [pow_succ] at this
    intro h; apply this; linear_combination h
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [rnT_nat, rnT_nat, zpow_natCast]
    have h := rn_qPoch_mul b p m
    have := hq m; have := hq2 m
    field_simp
    linear_combination (-(qPoch A p m * Z ^ m)) * h
  · rw [rnT_neg, rnT_neg]
    unfold rnN
    rw [zpow_neg, zpow_natCast]
    have h := rn_prod_pb b p m
    have hpk : p ^ m ≠ 0 := pow_ne_zero _ hp0
    generalize A ^ m * qPoch (p / A) p m * Z ^ m = D
    rcases eq_or_ne D 0 with rfl | hD
    · simp
    · field_simp
      linear_combination (-1 : ℂ) * h

theorem rnT_scale (hp0 : p ≠ 0) (n : ℤ) : rnT A b p (p * Z) n = p ^ n * rnT A b p Z n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [rnT_nat, rnT_nat, zpow_natCast]; ring
  · rw [rnT_neg, rnT_neg]
    unfold rnN
    rw [zpow_neg, zpow_natCast]
    have hpk : p ^ m ≠ 0 := pow_ne_zero _ hp0
    rw [mul_pow]
    generalize (∏ j ∈ Finset.range m, (b - p ^ (j + 1))) = Q
    generalize A ^ m * qPoch (p / A) p m = E
    generalize Z ^ m = W
    rcases eq_or_ne E 0 with rfl | hE <;> rcases eq_or_ne W 0 with rfl | hW <;>
      first | simp | (field_simp)
end PartB

section PartC
variable {A b p Z : ℂ}

/-- Geometric bound on the negative-index terms, uniform in `b'` with `‖b'‖ ≤ θ0 ‖A Z‖`. -/
theorem rn_bound_neg (hp : ‖p‖ < 1) (hA : A ≠ 0) (hA' : ∀ j : ℕ, 1 - p / A * p ^ j ≠ 0)
    (hZ0 : Z ≠ 0) (θ0 : ℝ) (h0 : 0 ≤ θ0) (h1 : θ0 < 1) :
    ∃ C : ℝ, ∀ (b' : ℂ) (k : ℕ), ‖b'‖ ≤ θ0 * ‖A * Z‖ →
      ‖rnN A b' p Z k‖ ≤ C * ((1 + θ0) / 2) ^ k := by
  obtain ⟨c, hc, hcP⟩ := rn_qPoch_lower (p / A) p hp hA'
  set θ : ℝ := (1 + θ0) / 2 with hθ
  have hθpos : 0 < θ := by rw [hθ]; linarith
  have hθ0 : θ0 ≤ θ := by rw [hθ]; linarith
  set R : ℝ := ‖A * Z‖ with hR
  have hRpos : 0 < R := norm_pos_iff.2 (mul_ne_zero hA hZ0)
  refine ⟨Real.exp (1 / (θ * R * (1 - ‖p‖))) / c, fun b' k hb' => ?_⟩
  unfold rnN
  rw [norm_div, norm_prod]
  have hden : R ^ k * c ≤ ‖A ^ k * qPoch (p / A) p k * Z ^ k‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hR, norm_mul, mul_pow]
    calc ‖A‖ ^ k * ‖Z‖ ^ k * c ≤ ‖A‖ ^ k * ‖Z‖ ^ k * ‖qPoch (p / A) p k‖ :=
          mul_le_mul_of_nonneg_left (hcP k) (by positivity)
      _ = _ := by ring
  have hnum : ∏ j ∈ Finset.range k, ‖b' - p ^ (j + 1)‖ ≤
      (θ * R) ^ k * Real.exp (1 / (θ * R * (1 - ‖p‖))) := by
    calc ∏ j ∈ Finset.range k, ‖b' - p ^ (j + 1)‖
        ≤ ∏ j ∈ Finset.range k, (θ * R * (1 + ‖p‖ ^ (j + 1) / (θ * R))) := by
          refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
          calc ‖b' - p ^ (j + 1)‖ ≤ ‖b'‖ + ‖p ^ (j + 1)‖ := norm_sub_le _ _
            _ ≤ θ0 * R + ‖p‖ ^ (j + 1) := by rw [norm_pow]; linarith
            _ ≤ θ * R + ‖p‖ ^ (j + 1) := by nlinarith
            _ = _ := by field_simp
      _ = (θ * R) ^ k * ∏ j ∈ Finset.range k, (1 + ‖p‖ ^ (j + 1) / (θ * R)) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ (θ * R) ^ k * Real.exp (1 / (θ * R * (1 - ‖p‖))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (rn_prod_one_add_le_exp (fun j => ‖p‖ ^ (j + 1) / (θ * R))
            (fun j => by positivity) k).trans (Real.exp_le_exp.2 ?_)
          rw [← Finset.sum_div]
          have : ∑ j ∈ Finset.range k, ‖p‖ ^ (j + 1) ≤ 1 / (1 - ‖p‖) := by
            calc ∑ j ∈ Finset.range k, ‖p‖ ^ (j + 1) ≤ ∑ j ∈ Finset.range k, ‖p‖ ^ j :=
                  Finset.sum_le_sum fun j _ => pow_le_pow_of_le_one (norm_nonneg _) hp.le (by omega)
              _ ≤ _ := rn_sum_geom_le _ (norm_nonneg _) hp k
          calc _ ≤ (1 / (1 - ‖p‖)) / (θ * R) := by gcongr
            _ = _ := by field_simp
  have hpos : 0 < R ^ k * c := by positivity
  rw [div_le_iff₀ (lt_of_lt_of_le hpos hden)]
  calc ∏ j ∈ Finset.range k, ‖b' - p ^ (j + 1)‖
      ≤ (θ * R) ^ k * Real.exp (1 / (θ * R * (1 - ‖p‖))) := hnum
    _ = Real.exp (1 / (θ * R * (1 - ‖p‖))) / c * θ ^ k * (R ^ k * c) := by
        rw [mul_pow]; field_simp
    _ ≤ _ := by gcongr

theorem rn_inv_le (x : ℂ) (hx : ‖x‖ ≤ 1 / 2) : ‖(1 - x)‖⁻¹ ≤ 1 + 2 * ‖x‖ := by
  have h1 : 1 - ‖x‖ ≤ ‖1 - x‖ := by simpa using norm_sub_norm_le (1 : ℂ) x
  have h2 : 0 < 1 - ‖x‖ := by linarith
  calc ‖1 - x‖⁻¹ ≤ (1 - ‖x‖)⁻¹ := inv_anti₀ h2 h1
    _ ≤ 1 + 2 * ‖x‖ := by
      rw [inv_eq_one_div, div_le_iff₀ h2]; nlinarith [norm_nonneg x]

/-- Uniform bound on the positive-index terms for `‖b'‖ ≤ 1/2`. -/
theorem rn_pos_bound (hp : ‖p‖ < 1) (b' : ℂ) (hb' : ‖b'‖ ≤ 1 / 2) (n : ℕ) :
    ‖qPoch A p n / qPoch b' p n‖ ≤
      Real.exp (‖A‖ / (1 - ‖p‖)) * Real.exp (1 / (1 - ‖p‖)) := by
  rw [norm_div]
  have hne : ∀ j : ℕ, ‖1 - b' * p ^ j‖ ≠ 0 := fun j => by
    have h1 : 1 - ‖b' * p ^ j‖ ≤ ‖1 - b' * p ^ j‖ := by simpa using norm_sub_norm_le (1 : ℂ) (b' * p ^ j)
    have : ‖b' * p ^ j‖ ≤ 1 / 2 := by
      rw [norm_mul, norm_pow]
      calc ‖b'‖ * ‖p‖ ^ j ≤ 1 / 2 * 1 := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hp.le
        _ = 1 / 2 := by ring
    intro h; linarith
  have h2 : ‖qPoch b' p n‖⁻¹ ≤ Real.exp (1 / (1 - ‖p‖)) := by
    unfold qPoch
    rw [norm_prod, ← Finset.prod_inv_distrib]
    calc ∏ j ∈ Finset.range n, ‖1 - b' * p ^ j‖⁻¹ ≤ ∏ j ∈ Finset.range n, (1 + 2 * (‖b'‖ * ‖p‖ ^ j)) := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
          have := rn_inv_le (b' * p ^ j) (by
            rw [norm_mul, norm_pow]
            calc ‖b'‖ * ‖p‖ ^ j ≤ 1 / 2 * 1 := by
                  gcongr; exact pow_le_one₀ (norm_nonneg _) hp.le
              _ = 1 / 2 := by ring)
          simpa [norm_mul, norm_pow] using this
      _ ≤ Real.exp (∑ j ∈ Finset.range n, 2 * (‖b'‖ * ‖p‖ ^ j)) :=
          rn_prod_one_add_le_exp (fun j => 2 * (‖b'‖ * ‖p‖ ^ j)) (fun j => by positivity) n
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          calc 2 * (‖b'‖ * ∑ j ∈ Finset.range n, ‖p‖ ^ j) ≤ 2 * (1 / 2 * (1 / (1 - ‖p‖))) := by
                gcongr
                exact rn_sum_geom_le _ (norm_nonneg _) hp n
            _ = _ := by ring
  have := rn_norm_qPoch_le A p hp n
  rw [div_eq_mul_inv]
  exact mul_le_mul this h2 (by positivity) (by positivity)

theorem rn_summable_pos (hp : ‖p‖ < 1) (hZ : ‖Z‖ < 1) (hb : ∀ j : ℕ, 1 - b * p ^ j ≠ 0) :
    Summable fun n : ℕ => rnT A b p Z n := by
  obtain ⟨c, hc, hcb⟩ := rn_qPoch_lower b p hp hb
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (norm_nonneg _) hZ).mul_left
      (Real.exp (‖A‖ / (1 - ‖p‖)) / c)) fun n => ?_
  rw [rnT_nat, norm_mul, norm_div, norm_pow]
  calc ‖qPoch A p n‖ / ‖qPoch b p n‖ * ‖Z‖ ^ n ≤
        Real.exp (‖A‖ / (1 - ‖p‖)) / c * ‖Z‖ ^ n := by
        gcongr
        · exact rn_norm_qPoch_le A p hp n
        · exact hcb n
    _ = _ := by ring

theorem rn_summable_neg (hp : ‖p‖ < 1) (hA : A ≠ 0) (hA' : ∀ j : ℕ, 1 - p / A * p ^ j ≠ 0)
    (hZ0 : Z ≠ 0)
    (hbZ : ‖b‖ < ‖A * Z‖ ∨ ∃ j : ℕ, 1 ≤ j ∧ b = p ^ j) :
    Summable fun k : ℕ => rnN A b p Z k := by
  rcases hbZ with h | ⟨j, hj, rfl⟩
  · have hR : 0 < ‖A * Z‖ := norm_pos_iff.2 (mul_ne_zero hA hZ0)
    obtain ⟨C, hC⟩ := rn_bound_neg hp hA hA' hZ0 (‖b‖ / ‖A * Z‖) (by positivity)
      ((div_lt_one hR).2 h)
    have hθ : (1 + ‖b‖ / ‖A * Z‖) / 2 < 1 := by
      have := (div_lt_one hR).2 h; linarith
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) hθ).mul_left C) fun k => ?_
    exact hC b k (by rw [div_mul_cancel₀ _ hR.ne'])
  · refine summable_of_ne_finset_zero (s := Finset.range j) fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    unfold rnN
    rw [Finset.prod_eq_zero (i := j - 1) (Finset.mem_range.2 (by omega))]
    · simp
    · rw [show j - 1 + 1 = j by omega]; ring

/-- The bilateral series converges. The second hypothesis on `b` is either the annulus condition or
`b = p^j` (then the negative part has finite support). -/
theorem rn_summable (hp : ‖p‖ < 1) (hA : A ≠ 0) (hA' : ∀ j : ℕ, 1 - p / A * p ^ j ≠ 0)
    (hZ0 : Z ≠ 0) (hZ : ‖Z‖ < 1) (hb : ∀ j : ℕ, 1 - b * p ^ j ≠ 0)
    (hbZ : ‖b‖ < ‖A * Z‖ ∨ ∃ j : ℕ, 1 ≤ j ∧ b = p ^ j) :
    Summable (rnT A b p Z) := by
  refine Summable.of_nat_of_neg_add_one (rn_summable_pos hp hZ hb) ?_
  have := (rn_summable_neg hp hA hA' hZ0 hbZ)
  rw [← summable_nat_add_iff 1] at this
  refine this.congr fun k => ?_
  have e : (-((k : ℤ) + 1)) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, rnT_neg]
end PartC

section PartD
variable {A b p Z : ℂ}

/-- The `b → pb` functional equation for the bilateral series. -/
theorem rn_sum_rec (hp0 : p ≠ 0) (hA : A ≠ 0) (hA' : ∀ j : ℕ, 1 - p / A * p ^ j ≠ 0)
    (hZ0 : Z ≠ 0) (hb : ∀ j : ℕ, 1 - b * p ^ j ≠ 0)
    (hS : Summable (rnT A b p Z)) (hS2 : Summable (rnT A (p * b) p Z))
    (hU : Summable (rnT A (p * b) p (p * Z))) :
    (1 - b) * (A * Z - b) * ∑' n, rnT A b p Z n = Z * (A - b) * ∑' n, rnT A (p * b) p Z n := by
  have hb2 : ∀ j : ℕ, 1 - p * b * p ^ j ≠ 0 := fun j => by
    have := hb (j + 1); rw [pow_succ] at this
    intro h; apply this; linear_combination h
  set S := ∑' n, rnT A b p Z n
  set S2 := ∑' n, rnT A (p * b) p Z n
  set U := ∑' n, rnT A (p * b) p (p * Z) n
  have hU' : HasSum (fun n : ℤ => p ^ n * rnT A (p * b) p Z n) U := by
    have e : (fun n : ℤ => p ^ n * rnT A (p * b) p Z n) = rnT A (p * b) p (p * Z) :=
      funext fun n => (rnT_scale hp0 n).symm
    rw [e]; exact hU.hasSum
  -- g n = t(pb)_n (1 - b p^n)
  set g : ℤ → ℂ := fun n => rnT A (p * b) p Z n * (1 - b * p ^ n) with hg
  have h1 : HasSum g ((1 - b) * S) := by
    have e : g = fun n => (1 - b) * rnT A b p Z n :=
      funext fun n => rnT_rec2 hp0 hb n
    rw [e]; exact hS.hasSum.mul_left _
  have h1' : HasSum g (S2 - b * U) := by
    have e : g = fun n => rnT A (p * b) p Z n - b * (p ^ n * rnT A (p * b) p Z n) :=
      funext fun n => by simp only [hg]; ring
    rw [e]; exact hS2.hasSum.sub (hU'.mul_left b)
  have h2 : HasSum (fun n => g (n + 1)) ((1 - b) * S) :=
    ((Equiv.addRight (1 : ℤ)).hasSum_iff (f := g)).2 h1
  have h2' : HasSum (fun n => g (n + 1)) (Z * (S2 - A * U)) := by
    have e : (fun n => g (n + 1)) =
        fun n => Z * (rnT A (p * b) p Z n - A * (p ^ n * rnT A (p * b) p Z n)) := by
      funext n
      have := rnT_rec1 (A := A) (b := p * b) (Z := Z) hp0 hA hb2 hA' hZ0 n
      simp only [hg]
      rw [zpow_add_one₀ hp0]
      calc _ = rnT A (p * b) p Z (n + 1) * (1 - p * b * p ^ n) := by ring_nf
        _ = _ := by rw [this]; ring
    rw [e]; exact (hS2.hasSum.sub (hU'.mul_left A)).mul_left Z
  have e1 : (1 - b) * S = S2 - b * U := h1.unique h1'
  have e2 : (1 - b) * S = Z * (S2 - A * U) := h2.unique h2'
  linear_combination (A * Z - b) * e1 + b * (e1 - e2)
end PartD

section PartE
variable {A b p Z : ℂ}

/-- Domination profile on `ℤ`: `C₁ ‖Z‖^m` for `m ≥ 0` and `C₂ θ^(k+1)` for `-(k+1)`. -/
def rnBound (C₁ C₂ r θ : ℝ) : ℤ → ℝ
  | (m : ℕ) => C₁ * r ^ m
  | .negSucc k => C₂ * θ ^ (k + 1)

theorem rnBound_summable {C₁ C₂ r θ : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hθ0 : 0 ≤ θ) (hθ : θ < 1) :
    Summable (rnBound C₁ C₂ r θ) := by
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · exact (summable_geometric_of_lt_one hr0 hr).mul_left C₁
  · have : Summable fun k : ℕ => C₂ * θ ^ (k + 1) :=
      ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hθ0 hθ)).mul_left C₂
    refine this.congr fun k => ?_
    have e : (-((k : ℤ) + 1)) = Int.negSucc k := by simp [Int.negSucc_eq]
    rw [e]; rfl

/-- `S̃(b')` is continuous at `b' = 0`. -/
theorem rn_tendsto_zero (hp : ‖p‖ < 1) (hA : A ≠ 0) (hA' : ∀ j : ℕ, 1 - p / A * p ^ j ≠ 0)
    (hZ0 : Z ≠ 0) (hZ : ‖Z‖ < 1) :
    Tendsto (fun b' : ℂ => ∑' n, rnT A b' p Z n) (𝓝 0) (𝓝 (∑' n, rnT A 0 p Z n)) := by
  have hR : 0 < ‖A * Z‖ := norm_pos_iff.2 (mul_ne_zero hA hZ0)
  obtain ⟨C₂, hC₂⟩ := rn_bound_neg hp hA hA' hZ0 (1 / 2) (by norm_num) (by norm_num)
  set C₁ := Real.exp (‖A‖ / (1 - ‖p‖)) * Real.exp (1 / (1 - ‖p‖))
  have hsum : Summable (rnBound C₁ C₂ ‖Z‖ ((1 + 1 / 2) / 2)) :=
    rnBound_summable (norm_nonneg _) hZ (by norm_num) (by norm_num)
  refine tendsto_tsum_of_dominated_convergence hsum ?_ ?_
  · intro k
    rcases k with n | k
    · simp only [Int.ofNat_eq_natCast, rnT_nat]
      have hc : Continuous fun b' : ℂ => qPoch b' p n := by
        unfold qPoch; fun_prop
      have h0 : qPoch (0 : ℂ) p n ≠ 0 := by simp [qPoch]
      exact ((continuousAt_const.div hc.continuousAt h0).mul continuousAt_const).tendsto
    · simp only [rnT]
      have hc : Continuous fun b' : ℂ => rnN A b' p Z (k + 1) := by
        unfold rnN; fun_prop
      exact hc.continuousAt.tendsto
  · have hδ : 0 < min (1 / 2) (1 / 2 * ‖A * Z‖) := lt_min (by norm_num) (by positivity)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hδ] with b' hb' k
    rw [mem_closedBall_zero_iff] at hb'
    rcases k with n | k
    · simp only [Int.ofNat_eq_natCast, rnT_nat, rnBound]
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right (rn_pos_bound hp b' (hb'.trans (min_le_left _ _)) n)
        (by positivity)
    · simp only [rnT, rnBound]
      exact hC₂ b' (k + 1) (hb'.trans (min_le_right _ _))
end PartE

section PartF

/-- The `q`-binomial theorem (Cauchy), from `MathlibGap.hasSum_cauchy_qBinomial`. -/
theorem rn_qbinomial (A p z : ℂ) (hp : ‖p‖ < 1) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => qPoch A p n / qPoch p p n * z ^ n) (qPochInf (A * z) p / qPochInf z p) := by
  simpa only [qPoch, qPochInf, ← pow_succ'] using MathlibGap.hasSum_cauchy_qBinomial A p z hp hz
end PartF

section PartG
/-- Parameter `b` is admissible: no vanishing `(b;p)_n`, and either inside the annulus or a
power `p^j` (`j ≥ 1`, where the negative part of the series has finite support). -/
def RnHB (A p Z b : ℂ) : Prop :=
  (∀ j : ℕ, 1 - b * p ^ j ≠ 0) ∧ (‖b‖ < ‖A * Z‖ ∨ ∃ j : ℕ, 1 ≤ j ∧ b = p ^ j)

variable {A b p Z : ℂ}

theorem rn_nv_mul (h : ∀ j : ℕ, 1 - b * p ^ j ≠ 0) : ∀ j : ℕ, 1 - p * b * p ^ j ≠ 0 := fun j => by
  have := h (j + 1); rw [pow_succ] at this
  intro h'; apply this; linear_combination h'

theorem RnHB.mul (h : RnHB A p Z b) (hp : ‖p‖ < 1) : RnHB A p Z (p * b) := by
  refine ⟨rn_nv_mul h.1, ?_⟩
  rcases h.2 with h2 | ⟨j, hj, rfl⟩
  · left
    rw [norm_mul]; nlinarith [norm_nonneg p, norm_nonneg b]
  · right; exact ⟨j + 1, by omega, by ring⟩

theorem RnHB.scale (h : RnHB A p Z b) (hp0 : p ≠ 0) : RnHB A p (p * Z) (p * b) := by
  refine ⟨rn_nv_mul h.1, ?_⟩
  rcases h.2 with h2 | ⟨j, hj, rfl⟩
  · left
    have hp' : 0 < ‖p‖ := norm_pos_iff.2 hp0
    calc ‖p * b‖ = ‖p‖ * ‖b‖ := norm_mul _ _
      _ < ‖p‖ * ‖A * Z‖ := by gcongr
      _ = ‖A * (p * Z)‖ := by rw [norm_mul, norm_mul, norm_mul]; ring
  · right; exact ⟨j + 1, by omega, by ring⟩

section
variable (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (hA : A ≠ 0) (hA' : ∀ j : ℕ, 1 - p / A * p ^ j ≠ 0)
  (hZ0 : Z ≠ 0) (hZ : ‖Z‖ < 1)
include hp hp0 hA hA' hZ0 hZ

theorem rn_good (h : RnHB A p Z b) :
    (1 - b) * (A * Z - b) * ∑' n, rnT A b p Z n = Z * (A - b) * ∑' n, rnT A (p * b) p Z n := by
  have h2 := h.mul hp
  have h3 := h.scale hp0
  have hpZ : ‖p * Z‖ < 1 := by
    rw [norm_mul]; nlinarith [norm_nonneg p, norm_nonneg Z]
  exact rn_sum_rec hp0 hA hA' hZ0 h.1
    (rn_summable hp hA hA' hZ0 hZ h.1 h.2) (rn_summable hp hA hA' hZ0 hZ h2.1 h2.2)
    (rn_summable hp hA hA' (mul_ne_zero hp0 hZ0) hpZ h3.1 h3.2)

/-- Iterating the functional equation `k` times. -/
theorem rn_iter (k : ℕ) : ∀ {b : ℂ}, RnHB A p Z b →
    (∑' n, rnT A b p Z n) * qPoch b p k * qPoch (b / (A * Z)) p k
      = (∑' n, rnT A (p ^ k * b) p Z n) * qPoch (b / A) p k := by
  induction k with
  | zero => intro b _; simp [rn_qPoch_zero]
  | succ k ih =>
    intro b h
    have ih' := ih (h.mul hp)
    have key := rn_good hp hp0 hA hA' hZ0 hZ h
    have hAZ : A * Z ≠ 0 := mul_ne_zero hA hZ0
    have key2 : (1 - b) * (1 - b / (A * Z)) * ∑' n, rnT A b p Z n
        = (1 - b / A) * ∑' n, rnT A (p * b) p Z n := by
      apply mul_left_cancel₀ hAZ
      calc A * Z * ((1 - b) * (1 - b / (A * Z)) * ∑' n, rnT A b p Z n)
          = (1 - b) * (A * Z - b) * ∑' n, rnT A b p Z n := by field_simp
        _ = Z * (A - b) * ∑' n, rnT A (p * b) p Z n := key
        _ = A * Z * ((1 - b / A) * ∑' n, rnT A (p * b) p Z n) := by field_simp
    rw [rn_qPoch_succ', rn_qPoch_succ', rn_qPoch_succ' (b / A)]
    have e1 : p * (b / (A * Z)) = p * b / (A * Z) := by ring
    have e2 : p * (b / A) = p * b / A := by ring
    have e3 : p ^ (k + 1) * b = p ^ k * (p * b) := by ring
    rw [e1, e2, e3]
    calc (∑' n, rnT A b p Z n) * ((1 - b) * qPoch (p * b) p k) * ((1 - b / (A * Z)) * qPoch (p * b / (A * Z)) p k)
        = ((1 - b) * (1 - b / (A * Z)) * ∑' n, rnT A b p Z n) *
            (qPoch (p * b) p k * qPoch (p * b / (A * Z)) p k) := by ring
      _ = (1 - b / A) * ((∑' n, rnT A (p * b) p Z n) * qPoch (p * b) p k * qPoch (p * b / (A * Z)) p k) := by
          rw [key2]; ring
      _ = _ := by rw [ih']; ring

theorem rn_limit (h : RnHB A p Z b) :
    (∑' n, rnT A b p Z n) * qPochInf b p * qPochInf (b / (A * Z)) p
      = (∑' n, rnT A 0 p Z n) * qPochInf (b / A) p := by
  have hl : Tendsto (fun k : ℕ => (∑' n, rnT A b p Z n) * qPoch b p k * qPoch (b / (A * Z)) p k)
      atTop (𝓝 ((∑' n, rnT A b p Z n) * qPochInf b p * qPochInf (b / (A * Z)) p)) :=
    ((rn_tendsto_qPoch b p hp).const_mul _).mul (rn_tendsto_qPoch _ p hp)
  have hp1 : Tendsto (fun k : ℕ => p ^ k * b) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const b
  have hr : Tendsto (fun k : ℕ => (∑' n, rnT A (p ^ k * b) p Z n) * qPoch (b / A) p k) atTop
      (𝓝 ((∑' n, rnT A 0 p Z n) * qPochInf (b / A) p)) :=
    ((rn_tendsto_zero hp hA hA' hZ0 hZ).comp hp1).mul (rn_tendsto_qPoch _ p hp)
  exact tendsto_nhds_unique hl (hr.congr fun k => (rn_iter hp hp0 hA hA' hZ0 hZ k h).symm)

end
end PartG

section PartH
variable {A b p Z : ℂ}

theorem rn_nv (hp : ‖p‖ < 1) {x : ℂ} (hx : ‖x‖ < 1) (j : ℕ) : 1 - x * p ^ j ≠ 0 := fun h => by
  have : x * p ^ j = 1 := by linear_combination -h
  have h2 : ‖x * p ^ j‖ = 1 := by rw [this]; simp
  rw [norm_mul, norm_pow] at h2
  have : ‖x‖ * ‖p‖ ^ j < 1 := by
    calc ‖x‖ * ‖p‖ ^ j ≤ ‖x‖ * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg _) hp.le
      _ < 1 := by simpa using hx
  linarith

theorem rn_nvInf (hp : ‖p‖ < 1) {x : ℂ} (hx : ‖x‖ < 1) : qPochInf x p ≠ 0 :=
  rn_qPochInf_ne_zero x p hp (rn_nv hp hx)

section
variable (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (hA : A ≠ 0) (hA' : ∀ j : ℕ, 1 - p / A * p ^ j ≠ 0)
  (hZ0 : Z ≠ 0) (hZ : ‖Z‖ < 1)
include hp hp0 hA hA' hZ0 hZ

/-- The value of the series at `b = 0`, from the `q`-binomial theorem at `b = p`. -/
theorem rn_value_zero :
    (∑' n, rnT A 0 p Z n) * qPochInf (p / A) p
      = qPochInf (A * Z) p / qPochInf Z p * qPochInf p p * qPochInf (p / (A * Z)) p := by
  have hHB : RnHB A p Z p := ⟨rn_nv hp hp, Or.inr ⟨1, le_refl _, by simp⟩⟩
  have hlim := rn_limit hp hp0 hA hA' hZ0 hZ hHB
  have hS : HasSum (rnT A p p Z) (qPochInf (A * Z) p / qPochInf Z p) := by
    have h0 : HasSum (fun n : ℕ => rnT A p p Z (-((n : ℤ) + 1))) 0 := by
      have : (fun n : ℕ => rnT A p p Z (-((n : ℤ) + 1))) = fun _ => 0 := by
        funext n
        have e : (-((n : ℤ) + 1)) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [e, rnT_neg]
        unfold rnN
        rw [Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 (by omega)) (by ring)]
        simp only [zero_div]
      rw [this]; exact hasSum_zero
    have := HasSum.of_nat_of_neg_add_one (f := rnT A p p Z) (rn_qbinomial A p Z hp hZ) h0
    simpa using this
  rw [hS.tsum_eq] at hlim
  exact hlim.symm

theorem rn_tilde (hb : RnHB A p Z b) (hbZ : ‖b‖ < ‖A * Z‖) :
    HasSum (rnT A b p Z)
      (qPochInf p p * qPochInf (b / A) p * qPochInf (A * Z) p * qPochInf (p / (A * Z)) p
        / (qPochInf b p * qPochInf (p / A) p * qPochInf Z p * qPochInf (b / (A * Z)) p)) := by
  have hsum := rn_summable hp hA hA' hZ0 hZ hb.1 (Or.inl hbZ)
  have hAZ : 0 < ‖A * Z‖ := norm_pos_iff.2 (mul_ne_zero hA hZ0)
  have h1 := rn_limit hp hp0 hA hA' hZ0 hZ hb
  have h2 := rn_value_zero hp hp0 hA hA' hZ0 hZ
  have n1 : qPochInf b p ≠ 0 := rn_qPochInf_ne_zero b p hp hb.1
  have n2 : qPochInf (b / (A * Z)) p ≠ 0 := rn_nvInf hp (by
    rw [norm_div]; exact (div_lt_one hAZ).2 hbZ)
  have n3 : qPochInf (p / A) p ≠ 0 := rn_qPochInf_ne_zero _ p hp hA'
  have n4 : qPochInf Z p ≠ 0 := rn_nvInf hp hZ
  have := hsum.hasSum
  convert this using 1
  have h2' : (∑' n, rnT A 0 p Z n) * qPochInf (p / A) p * qPochInf Z p
      = qPochInf (A * Z) p * qPochInf p p * qPochInf (p / (A * Z)) p := by
    rw [h2]; field_simp
  field_simp
  linear_combination (-(qPochInf (p / A) p * qPochInf Z p)) * h1 - qPochInf (b / A) p * h2'
end
end PartH

section PartI
/-- The bilateral term `(A;p)_n / (B;p)_n * Z^n` of Ramanujan's `1ψ1` for `n : ℤ`.
For `n = m ≥ 0` it is the finite term; for `n = -(m+1) < 0` it is
`(B/A)^(m+1) (p/B;p)_(m+1) / (p/A;p)_(m+1) * Z^(-(m+1))`, the same ratio reflected. -/
def rn1Term (A B p Z : ℂ) : ℤ → ℂ
  | (n : ℕ) => qPoch A p n / qPoch B p n * Z ^ n
  | .negSucc m => (B / A) ^ (m + 1) * qPoch (p / B) p (m + 1) / qPoch (p / A) p (m + 1)
      * (Z ^ (m + 1))⁻¹

theorem rn_pow_qPoch {B : ℂ} (hB0 : B ≠ 0) (p : ℂ) (k : ℕ) :
    B ^ k * qPoch (p / B) p k = ∏ j ∈ Finset.range k, (B - p ^ (j + 1)) := by
  induction k with
  | zero => simp [rn_qPoch_zero]
  | succ k ih =>
    rw [rn_qPoch_succ, Finset.prod_range_succ, ← ih]
    field_simp
    ring

theorem rn1Term_eq_rnT {A B p Z : ℂ} (hB0 : B ≠ 0) (hA : A ≠ 0) (hZ0 : Z ≠ 0)
    (hA' : ∀ j : ℕ, 1 - p / A * p ^ j ≠ 0) : rn1Term A B p Z = rnT A B p Z := by
  funext n
  rcases n with n | m
  · rfl
  · have hq : qPoch (p / A) p (m + 1) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hA' j
    have h := rn_pow_qPoch hB0 p (m + 1)
    simp only [rn1Term, rnT, rnN]
    rw [← h, div_pow]
    field_simp

theorem rn1_bilateral (A B p Z : ℂ) (hp : ‖p‖ < 1) (hp0 : p ≠ 0) (hA : A ≠ 0) (hB0 : B ≠ 0)
    (hZ : ‖Z‖ < 1) (hBZ : ‖B / A‖ < ‖Z‖)
    (hB : ∀ j : ℕ, B * p ^ j ≠ 1) (hA' : ∀ j : ℕ, p / A * p ^ j ≠ 1) :
    HasSum (rn1Term A B p Z)
      (qPochInf p p * qPochInf (B / A) p * qPochInf (A * Z) p * qPochInf (p / (A * Z)) p
        / (qPochInf B p * qPochInf (p / A) p * qPochInf Z p * qPochInf (B / (A * Z)) p)) := by
  have hAn : 0 < ‖A‖ := norm_pos_iff.2 hA
  have hZ0 : Z ≠ 0 := by
    intro h; rw [h, norm_zero] at hBZ; exact absurd hBZ (not_lt.2 (norm_nonneg _))
  have hA'' : ∀ j : ℕ, 1 - p / A * p ^ j ≠ 0 := fun j h => hA' j (by linear_combination -h)
  have hBZ' : ‖B‖ < ‖A * Z‖ := by
    rw [norm_div, div_lt_iff₀ hAn] at hBZ
    rw [norm_mul]; linarith
  have hb : RnHB A p Z B := ⟨fun j h => hB j (by linear_combination -h), Or.inl hBZ'⟩
  rw [rn1Term_eq_rnT hB0 hA hZ0 hA'']
  have := rn_tilde hp hp0 hA hA'' hZ0 hZ hb hBZ'
  exact this
end PartI

section PartJ
theorem rn_split {f : ℤ → ℂ} {S : ℂ} (h : HasSum f S) :
    ∃ s t : ℂ, HasSum (fun k : ℕ => f ((k : ℤ) + 1)) s ∧
      HasSum (fun k : ℕ => f (-((k : ℤ) + 1))) t ∧ f 0 + s + t = S := by
  have hsum := h.summable
  have hs1 : Summable fun n : ℕ => f n := hsum.comp_injective Nat.cast_injective
  have hs2 : Summable fun n : ℕ => f (-((n : ℤ) + 1)) :=
    hsum.comp_injective (i := fun n : ℕ => -((n : ℤ) + 1)) (fun a b h => by simpa using h)
  have hsplit := h.tsum_eq
  rw [tsum_of_nat_of_neg_add_one hs1 hs2] at hsplit
  refine ⟨(∑' n : ℕ, f n) - f 0, ∑' n : ℕ, f (-((n : ℤ) + 1)), ?_, hs2.hasSum, ?_⟩
  · have := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => f n)).2 hs1.hasSum
    simpa using this
  · rw [← hsplit]; ring
end PartJ

/-- Ramanujan's `1ψ1` specialised: the two one-sided series and the product identity. -/
theorem solution (α β z q : ℂ) (hq : ‖q‖ < 1) (hα0 : α ≠ 0) (hβ0 : β ≠ 0)
    (h1 : ‖β * q‖ < ‖z‖) (h2 : ‖z‖ * ‖α * q‖ < 1)
    (hα : ∀ k : ℕ, α * q ^ (2 * k + 2) ≠ 1) (hβ : ∀ k : ℕ, β * q ^ (2 * k + 2) ≠ 1) :
    ∃ s t : ℂ,
      HasSum (fun k : ℕ => qPoch (1 / α) (q ^ 2) (k + 1) * (-(α * q)) ^ (k + 1)
          / qPoch (β * q ^ 2) (q ^ 2) (k + 1) * z ^ (k + 1)) s ∧
      HasSum (fun k : ℕ => qPoch (1 / β) (q ^ 2) (k + 1) * (-(β * q)) ^ (k + 1)
          / qPoch (α * q ^ 2) (q ^ 2) (k + 1) * (1 / z) ^ (k + 1)) t ∧
      1 + s + t =
        qPochInf (-(q * z)) (q ^ 2) * qPochInf (-(q / z)) (q ^ 2)
            / (qPochInf (-(α * q * z)) (q ^ 2) * qPochInf (-(β * q / z)) (q ^ 2))
          * (qPochInf (q ^ 2) (q ^ 2) * qPochInf (α * β * q ^ 2) (q ^ 2)
            / (qPochInf (α * q ^ 2) (q ^ 2) * qPochInf (β * q ^ 2) (q ^ 2))) := by
  by_cases hq0 : q = 0
  · subst hq0
    refine ⟨0, 0, ?_, ?_, ?_⟩
    · convert hasSum_zero with k
      simp
    · convert hasSum_zero with k
      simp
    · simp [qPochInf]
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; exact absurd h1 (not_lt.2 (norm_nonneg _))
  have hp0 : q ^ 2 ≠ 0 := pow_ne_zero _ hq0
  have hp : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg q]
  have hαq : 0 < ‖α * q‖ := norm_pos_iff.2 (mul_ne_zero hα0 hq0)
  have hA : 1 / α ≠ 0 := one_div_ne_zero hα0
  have hB0 : β * q ^ 2 ≠ 0 := mul_ne_zero hβ0 hp0
  have hZ : ‖-(α * q * z)‖ < 1 := by rw [norm_neg, norm_mul, mul_comm]; exact h2
  have hBZ : ‖β * q ^ 2 / (1 / α)‖ < ‖-(α * q * z)‖ := by
    have e : β * q ^ 2 / (1 / α) = (α * q) * (β * q) := by field_simp
    rw [e, norm_neg, norm_mul (α * q) (β * q), norm_mul (α * q) z]
    exact mul_lt_mul_of_pos_left h1 hαq
  have hBj : ∀ j : ℕ, β * q ^ 2 * (q ^ 2) ^ j ≠ 1 := fun j => by
    have := hβ j; rwa [show β * q ^ (2 * j + 2) = β * q ^ 2 * (q ^ 2) ^ j by ring] at this
  have hAj : ∀ j : ℕ, q ^ 2 / (1 / α) * (q ^ 2) ^ j ≠ 1 := fun j => by
    have := hα j; rwa [show α * q ^ (2 * j + 2) = q ^ 2 / (1 / α) * (q ^ 2) ^ j by
      field_simp; ring] at this
  have hbil := rn1_bilateral (1 / α) (β * q ^ 2) (q ^ 2) (-(α * q * z)) hp hp0 hA hB0 hZ hBZ hBj hAj
  obtain ⟨s, t, hs, ht, hst⟩ := rn_split hbil
  have eBA : β * q ^ 2 / (1 / α) = α * β * q ^ 2 := by field_simp
  have eAZ : 1 / α * (-(α * q * z)) = -(q * z) := by field_simp
  have epAZ : q ^ 2 / (1 / α * (-(α * q * z))) = -(q / z) := by field_simp
  have epA : q ^ 2 / (1 / α) = α * q ^ 2 := by field_simp
  have eBAZ : β * q ^ 2 / (1 / α * (-(α * q * z))) = -(β * q / z) := by field_simp
  have epB : q ^ 2 / (β * q ^ 2) = 1 / β := by field_simp
  have hpow : ∀ n : ℕ, (α * β * q ^ 2) ^ n * ((-(α * q * z)) ^ n)⁻¹
      = (-(β * q)) ^ n * (1 / z) ^ n := fun n => by
    rw [← inv_pow, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
  refine ⟨s, t, ?_, ?_, ?_⟩
  · have e : (fun k : ℕ => qPoch (1 / α) (q ^ 2) (k + 1) * (-(α * q)) ^ (k + 1)
          / qPoch (β * q ^ 2) (q ^ 2) (k + 1) * z ^ (k + 1))
        = fun k : ℕ => rn1Term (1 / α) (β * q ^ 2) (q ^ 2) (-(α * q * z)) ((k : ℤ) + 1) := by
      funext k
      have : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [this]
      show _ = qPoch (1 / α) (q ^ 2) (k + 1) / qPoch (β * q ^ 2) (q ^ 2) (k + 1)
        * (-(α * q * z)) ^ (k + 1)
      rw [show -(α * q * z) = (-(α * q)) * z by ring, mul_pow]
      ring
    rw [e]; exact hs
  · have e : (fun k : ℕ => qPoch (1 / β) (q ^ 2) (k + 1) * (-(β * q)) ^ (k + 1)
          / qPoch (α * q ^ 2) (q ^ 2) (k + 1) * (1 / z) ^ (k + 1))
        = fun k : ℕ => rn1Term (1 / α) (β * q ^ 2) (q ^ 2) (-(α * q * z)) (-((k : ℤ) + 1)) := by
      funext k
      have : (-((k : ℤ) + 1)) = Int.negSucc k := by simp [Int.negSucc_eq]
      rw [this]
      show _ = (β * q ^ 2 / (1 / α)) ^ (k + 1) * qPoch (q ^ 2 / (β * q ^ 2)) (q ^ 2) (k + 1)
        / qPoch (q ^ 2 / (1 / α)) (q ^ 2) (k + 1) * ((-(α * q * z)) ^ (k + 1))⁻¹
      rw [eBA, epB, epA]
      have := hpow (k + 1)
      calc _ = qPoch (1 / β) (q ^ 2) (k + 1) / qPoch (α * q ^ 2) (q ^ 2) (k + 1)
            * ((-(β * q)) ^ (k + 1) * (1 / z) ^ (k + 1)) := by ring
        _ = _ := by rw [← this]; ring
    rw [e]; exact ht
  · have h0 : rn1Term (1 / α) (β * q ^ 2) (q ^ 2) (-(α * q * z)) 0 = 1 := by
      show rn1Term (1 / α) (β * q ^ 2) (q ^ 2) (-(α * q * z)) ((0 : ℕ) : ℤ) = 1
      simp [rn1Term, rn_qPoch_zero]
    rw [h0] at hst
    rw [epAZ, eBAZ, eAZ, eBA, epA] at hst
    rw [hst]
    ring
