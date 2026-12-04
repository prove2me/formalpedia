-- Prove2me | solution 2 for TaoFivePrimes.exp_sum_estimate_large_q_unit
-- status  : ACCEPTED   (prove)
-- author  : @go6602
-- created : 2026-12-04T07:53:59.819576+00:00
-- url     : https://prove2.me/submissions/2baabaa0-86ab-46ae-86a2-6e594bc783a0

import Mathlib
import Definitions.hex_30.hex_ef.Def_TaoFivePrimes_SmoothedExpSum
import Definitions.hex_48.hex_e5.Def_TaoFivePrimes_RepresentationCount
import Definitions.hex_06.hex_38.Def_TaoFivePrimes_Theorem51Sums
import Definitions.hex_c8.hex_b7.Def_TaoFivePrimes_TypeIEnvelopeInterfaces
import Theorems.hex_3a.hex_0a.Thm_TaoFivePrimes_theorem51_vaughan_split_repaired
import Theorems.hex_d0.hex_fd.Thm_TaoFivePrimes_theorem51_typeI_bound
import Theorems.hex_60.hex_5a.Thm_TaoFivePrimes_theorem51_typeII_bound
import Theorems.hex_cb.hex_a0.Thm_TaoFivePrimes_small_q_modulus_transfer_source_envelope

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace ExpSumLargeQUnitProof

open Complex Real Finset TaoFivePrimes TaoFivePrimes.TypeIOuterDAssembly
open scoped BigOperators ArithmeticFunction.vonMangoldt

/-! ### Step 1: Elementary numerical constants -/

private lemma log_two_lt : Real.log 2 < 7 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 5
  norm_num [Finset.sum_range_succ] at h
  linarith

private lemma log_four_lt : Real.log 4 < 14 / 10 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  linarith [log_two_lt]

private lemma log_four_e_div_pi_lt : Real.log (4 * Real.exp 1 / Real.pi) < 13 / 10 := by
  have hpos : 0 < 4 * Real.exp 1 / Real.pi := by positivity
  rw [Real.log_lt_iff_lt_exp hpos]
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hexp : (3.6 : ℝ) < Real.exp (13 / 10 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 13 / 10) 7
    norm_num [Finset.sum_range_succ] at h
    linarith
  rw [div_lt_iff₀ Real.pi_pos]
  nlinarith

private lemma log_hundred_gt : (46 / 10 : ℝ) < Real.log 100 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have he : Real.exp 1 < 68 / 25 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (46 / 10 : ℝ) ^ 5 < (100 : ℝ) ^ 5 := by
    have h1 : Real.exp (46 / 10 : ℝ) ^ 5 = Real.exp 1 ^ 23 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; norm_num
    rw [h1]
    calc Real.exp 1 ^ 23 < (68 / 25 : ℝ) ^ 23 :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
      _ < (100 : ℝ) ^ 5 := by norm_num
  by_contra hge
  push Not at hge
  have h5 : (100 : ℝ) ^ 5 ≤ Real.exp (46 / 10 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (by norm_num) hge 5
  linarith

private lemma exp_circle_add (a b : ℝ) :
    expCircle (a + b) = expCircle a * expCircle b := by
  unfold expCircle
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma exp_circle_mul_nat (a : ℝ) (k : ℕ) :
    expCircle (a * k) = expCircle a ^ k := by
  unfold expCircle
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma norm_exp_circle (θ : ℝ) : ‖expCircle θ‖ = 1 := by
  unfold expCircle
  have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑θ = ↑(2 * Real.pi * θ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_circle_sub_one_ge {θ : ℝ} (hθ : |θ| ≤ 1 / 2) :
    4 * |θ| ≤ ‖expCircle θ - 1‖ := by
  have hexp : expCircle θ = (Real.cos (2 * Real.pi * θ) : ℂ) +
      (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I := by
    unfold expCircle
    have h : (2 : ℂ) * ↑Real.pi * Complex.I * ↑θ = ↑(2 * Real.pi * θ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsq : ‖expCircle θ - 1‖ ^ 2 = (2 * Real.sin (Real.pi * θ)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hexp]
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, Complex.one_re,
      Complex.sub_im, Complex.add_im, Complex.mul_im, mul_one, zero_add, Complex.one_im]
    have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * θ)
    have h2 : Real.cos (2 * Real.pi * θ) = 1 - 2 * Real.sin (Real.pi * θ) ^ 2 := by
      have := Real.cos_two_mul' (Real.pi * θ)
      rw [show 2 * (Real.pi * θ) = 2 * Real.pi * θ by ring] at this
      have hcs1 := Real.cos_sq_add_sin_sq (Real.pi * θ)
      nlinarith
    nlinarith
  have hsin_ge : 2 * |θ| ≤ |Real.sin (Real.pi * θ)| := by
    have hpiθ : 0 ≤ Real.pi * |θ| := mul_nonneg Real.pi_pos.le (abs_nonneg θ)
    have hpiθ_le : Real.pi * |θ| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin_abs : |Real.sin (Real.pi * θ)| = Real.sin (Real.pi * |θ|) := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h] at hθ ⊢
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le h) (by nlinarith [Real.pi_pos]))
      · rw [abs_of_neg h] at hθ ⊢
        have hsin_nn : 0 ≤ Real.sin (Real.pi * (-θ)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi
            (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
        rw [show Real.pi * θ = -(Real.pi * (-θ)) by ring, Real.sin_neg, abs_neg,
          abs_of_nonneg hsin_nn]
    rw [hsin_abs]
    have hm := Real.mul_le_sin hpiθ hpiθ_le
    have hsimp : 2 / Real.pi * (Real.pi * |θ|) = 2 * |θ| := by
      field_simp [Real.pi_ne_zero]
    linarith
  have hsq_le : (4 * |θ|) ^ 2 ≤ ‖expCircle θ - 1‖ ^ 2 := by
    rw [hsq]
    have h1 : (2 * |Real.sin (Real.pi * θ)|) ^ 2 = (2 * Real.sin (Real.pi * θ)) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    rw [← h1]
    nlinarith [abs_nonneg θ, abs_nonneg (Real.sin (Real.pi * θ))]
  nlinarith [norm_nonneg (expCircle θ - 1), abs_nonneg θ]

/-! ### Step 2: Properties and unimodal total variation of `eta0` -/

private lemma eta0_nonneg (t : ℝ) : 0 ≤ eta0 t := by
  unfold eta0
  split_ifs
  · exact mul_nonneg (by norm_num) (le_max_left _ _)
  · exact le_rfl

private lemma eta0_le_four_log_two (t : ℝ) : eta0 t ≤ 4 * Real.log 2 := by
  unfold eta0
  split_ifs
  · have h : Real.log 2 - |Real.log (2 * t)| ≤ Real.log 2 := by linarith [abs_nonneg (Real.log (2 * t))]
    have h0 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [max_le h0 h]
  · linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

private lemma eta0_eq_zero_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) : eta0 t = 0 := by
  unfold eta0
  split_ifs with hpos
  · have h2t : 2 * t ≤ 1 / 2 := by linarith
    have hlog : Real.log (2 * t) ≤ -Real.log 2 := by
      calc Real.log (2 * t) ≤ Real.log (1 / 2 : ℝ) := Real.log_le_log (by linarith) h2t
        _ = -Real.log 2 := by rw [one_div, Real.log_inv]
    have habs : Real.log 2 ≤ |Real.log (2 * t)| := by
      rw [abs_of_nonpos (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])]
      linarith
    have hmax : max (0 : ℝ) (Real.log 2 - |Real.log (2 * t)|) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero]
  · rfl

private lemma eta0_eq_zero_of_one_le {t : ℝ} (ht : 1 ≤ t) : eta0 t = 0 := by
  unfold eta0
  split_ifs with hpos
  · have hlog : Real.log 2 ≤ Real.log (2 * t) := Real.log_le_log (by norm_num) (by linarith)
    have habs : Real.log 2 ≤ |Real.log (2 * t)| := hlog.trans (le_abs_self _)
    have hmax : max (0 : ℝ) (Real.log 2 - |Real.log (2 * t)|) = 0 := max_eq_left (by linarith)
    rw [hmax, mul_zero]
  · rfl

private lemma eta0_mono_left {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 1 / 2) :
    eta0 t₁ ≤ eta0 t₂ := by
  unfold eta0
  rw [if_pos h1, if_pos (lt_of_lt_of_le h1 h12)]
  have hlog1 : Real.log (2 * t₁) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hlog2 : Real.log (2 * t₂) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  have hlog12 : Real.log (2 * t₁) ≤ Real.log (2 * t₂) := Real.log_le_log (by linarith) (by linarith)
  rw [abs_of_nonpos hlog1, abs_of_nonpos hlog2]
  have : Real.log 2 - -Real.log (2 * t₁) ≤ Real.log 2 - -Real.log (2 * t₂) := by linarith
  gcongr

private lemma eta0_anti_right {t₁ t₂ : ℝ} (h1 : 1 / 2 ≤ t₁) (h12 : t₁ ≤ t₂) :
    eta0 t₂ ≤ eta0 t₁ := by
  unfold eta0
  rw [if_pos (by linarith), if_pos (by linarith)]
  have hlog1 : 0 ≤ Real.log (2 * t₁) := Real.log_nonneg (by linarith)
  have hlog2 : 0 ≤ Real.log (2 * t₂) := Real.log_nonneg (by linarith)
  have hlog12 : Real.log (2 * t₁) ≤ Real.log (2 * t₂) := Real.log_le_log (by linarith) (by linarith)
  rw [abs_of_nonneg hlog1, abs_of_nonneg hlog2]
  have : Real.log 2 - Real.log (2 * t₂) ≤ Real.log 2 - Real.log (2 * t₁) := by linarith
  gcongr

private lemma tv_unimodal {E : ℕ → ℝ} {M : ℕ} {K : ℝ}
    (hnonneg : ∀ j ≤ M, 0 ≤ E j) (hle : ∀ j ≤ M, E j ≤ K)
    (hsplit : ∃ m ≤ M, (∀ j < m, E j ≤ E (j + 1)) ∧ (∀ j, m ≤ j → j < M → E (j + 1) ≤ E j)) :
    E M + ∑ j ∈ Finset.range M, |E (j + 1) - E j| ≤ 2 * K := by
  rcases hsplit with ⟨m, hmM, hinc, hdec⟩
  have hpart : ∑ j ∈ Finset.range M, |E (j + 1) - E j| =
      (∑ j ∈ Finset.range m, |E (j + 1) - E j|) +
      (∑ j ∈ Finset.Ico m M, |E (j + 1) - E j|) := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr (fun j hj1 hj2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hj1 hj2; omega))]
    congr 1
    ext j
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hsum1 : ∑ j ∈ Finset.range m, |E (j + 1) - E j| = E m - E 0 := by
    calc ∑ j ∈ Finset.range m, |E (j + 1) - E j|
        = ∑ j ∈ Finset.range m, (E (j + 1) - E j) := Finset.sum_congr rfl fun j hj => by
            rw [Finset.mem_range] at hj
            exact abs_of_nonneg (sub_nonneg.mpr (hinc j hj))
      _ = E m - E 0 := Finset.sum_range_sub E m
  have hsum2 : ∑ j ∈ Finset.Ico m M, |E (j + 1) - E j| = E m - E M := by
    have hshift : ∑ j ∈ Finset.Ico m M, |E (j + 1) - E j| =
        ∑ k ∈ Finset.range (M - m), (E (m + k) - E (m + k + 1)) := by
      have h0 : 0 + m = m := zero_add m
      have h1 : M - m + m = M := Nat.sub_add_cancel hmM
      have hIco : ∑ j ∈ Finset.Ico m M, |E (j + 1) - E j| =
          ∑ k ∈ Finset.Ico 0 (M - m), |E (k + m + 1) - E (k + m)| := by
        conv_lhs => rw [← h0, ← h1]
        exact (Finset.sum_Ico_add' (fun j => |E (j + 1) - E j|) 0 (M - m) m).symm
      rw [hIco, Nat.Ico_zero_eq_range]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hle' := hdec (m + k) (Nat.le_add_right m k) (by omega)
      rw [show k + m = m + k by omega, abs_of_nonpos (sub_nonpos.mpr hle')]
      ring
    rw [hshift]
    have htel := Finset.sum_range_sub (fun k => -E (m + k)) (M - m)
    have heq : (∑ k ∈ Finset.range (M - m), (E (m + k) - E (m + k + 1))) =
        ∑ k ∈ Finset.range (M - m), (-E (m + (k + 1)) - -E (m + k)) := by
      refine Finset.sum_congr rfl fun k _ => by
        rw [show m + (k + 1) = m + k + 1 by omega]; ring
    rw [heq, htel, show m + (M - m) = M by omega, Nat.add_zero]
    ring
  rw [hpart, hsum1, hsum2]
  linarith [hnonneg 0 (Nat.zero_le M), hle m hmM]

private lemma eta0_grid_split {x : ℝ} (hx : 0 < x) {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    ∃ m ≤ M,
      (∀ j < m, eta0 ((d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / x) ≤
        eta0 ((d : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ) / x)) ∧
      (∀ j, m ≤ j → j < M →
        eta0 ((d : ℝ) * ((2 * (j + 1) + 1 : ℕ) : ℝ) / x) ≤
        eta0 ((d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / x)) := by
  let t : ℕ → ℝ := fun j => (d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / x
  have ht_pos : ∀ j, 0 < t j := fun j => by
    dsimp [t]; positivity
  have ht_mono : ∀ {a b}, a ≤ b → t a ≤ t b := fun {a b} hab => by
    dsimp [t]; gcongr
  by_cases h0 : 1 / 2 ≤ t 0
  · refine ⟨0, Nat.zero_le M, fun j hj => by omega, fun j _ _ =>
      eta0_anti_right (h0.trans (ht_mono (Nat.zero_le j))) (ht_mono (Nat.le_succ j))⟩
  · push Not at h0
    let S : Finset ℕ := (Finset.range (M + 1)).filter (fun j => t j ≤ 1 / 2)
    have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos M), h0.le⟩
    let j0 := S.max' ⟨0, h0S⟩
    have hj0S : j0 ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hj0_le : j0 ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj0S).1)
    have hj0_t : t j0 ≤ 1 / 2 := (Finset.mem_filter.mp hj0S).2
    by_cases hj0M : j0 = M
    · refine ⟨M, le_rfl, fun j hj => ?_, fun j h1 h2 => by omega⟩
      exact eta0_mono_left (ht_pos j) (ht_mono (Nat.le_succ j))
        ((ht_mono (by omega : j + 1 ≤ j0)).trans hj0_t)
    · have hj0_lt : j0 < M := lt_of_le_of_ne hj0_le hj0M
      have hsucc_gt : 1 / 2 < t (j0 + 1) := by
        by_contra hle
        push Not at hle
        have hmem : j0 + 1 ∈ S :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
        have := Finset.le_max' S (j0 + 1) hmem
        omega
      rcases le_total (eta0 (t j0)) (eta0 (t (j0 + 1))) with hmid | hmid
      · refine ⟨j0 + 1, by omega, fun j hj => ?_, fun j h1 h2 => ?_⟩
        · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
          · exact eta0_mono_left (ht_pos j) (ht_mono (Nat.le_succ j))
              ((ht_mono (by omega : j + 1 ≤ j0)).trans hj0_t)
          · exact hmid
        · exact eta0_anti_right (hsucc_gt.le.trans (ht_mono h1)) (ht_mono (Nat.le_succ j))
      · refine ⟨j0, hj0_le, fun j hj => ?_, fun j h1 h2 => ?_⟩
        · exact eta0_mono_left (ht_pos j) (ht_mono (Nat.le_succ j))
            ((ht_mono (by omega : j + 1 ≤ j0)).trans hj0_t)
        · rcases lt_or_eq_of_le h1 with hlt | rfl
          · exact eta0_anti_right (hsucc_gt.le.trans (ht_mono (by omega : j0 + 1 ≤ j)))
              (ht_mono (Nat.le_succ j))
          · exact hmid

/-! ### Step 3: Elementary Abel summation for geometric weights -/

private lemma abel_summation_geom (g : ℕ → ℝ) (z : ℂ) (hz1 : ‖z‖ = 1) (hzne : z ≠ 1) (M : ℕ) :
    ‖∑ j ∈ Finset.range (M + 1), (g j : ℂ) * z ^ j‖ ≤
      (2 / ‖z - 1‖) * (|g M| + ∑ j ∈ Finset.range M, |g (j + 1) - g j|) := by
  let S : ℕ → ℂ := fun k => ∑ j ∈ Finset.range (k + 1), z ^ j
  have hS_bound : ∀ k : ℕ, ‖S k‖ ≤ 2 / ‖z - 1‖ := by
    intro k
    have hgeom : S k * (z - 1) = z ^ (k + 1) - 1 := by
      dsimp [S]
      exact geom_sum_mul z (k + 1)
    have hne : ‖z - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hzne)
    have hpos : 0 < ‖z - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzne)
    rw [le_div_iff₀ hpos, ← norm_mul, hgeom]
    calc ‖z ^ (k + 1) - 1‖ ≤ ‖z ^ (k + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ (k + 1) + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz1, one_pow]; norm_num
  have hident : ∀ n : ℕ,
      (∑ j ∈ Finset.range (n + 1), (g j : ℂ) * z ^ j) =
        (g n : ℂ) * S n + ∑ j ∈ Finset.range n, ((g j - g (j + 1) : ℝ) : ℂ) * S j := by
    intro n
    induction n with
    | zero => simp [S]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hSn : S (n + 1) = S n + z ^ (n + 1) := by
        dsimp [S]; exact Finset.sum_range_succ _ (n + 1)
      rw [hSn]
      push_cast
      ring
  rw [hident M]
  have htri1 := norm_add_le ((g M : ℂ) * S M)
    (∑ j ∈ Finset.range M, ((g j - g (j + 1) : ℝ) : ℂ) * S j)
  have htri2 := norm_sum_le (Finset.range M)
    (fun j => ((g j - g (j + 1) : ℝ) : ℂ) * S j)
  have htermM : ‖(g M : ℂ) * S M‖ ≤ (2 / ‖z - 1‖) * |g M| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hS_bound M) (abs_nonneg _)
  have hsum_terms :
      (∑ j ∈ Finset.range M, ‖((g j - g (j + 1) : ℝ) : ℂ) * S j‖) ≤
        (2 / ‖z - 1‖) * ∑ j ∈ Finset.range M, |g (j + 1) - g j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hS_bound j) (abs_nonneg _)
  calc ‖(g M : ℂ) * S M + ∑ j ∈ Finset.range M, ((g j - g (j + 1) : ℝ) : ℂ) * S j‖
      ≤ ‖(g M : ℂ) * S M‖ + ∑ j ∈ Finset.range M, ‖((g j - g (j + 1) : ℝ) : ℂ) * S j‖ :=
        htri1.trans (add_le_add le_rfl htri2)
    _ ≤ (2 / ‖z - 1‖) * |g M| + (2 / ‖z - 1‖) * ∑ j ∈ Finset.range M, |g (j + 1) - g j| :=
        add_le_add htermM hsum_terms
    _ = (2 / ‖z - 1‖) * (|g M| + ∑ j ∈ Finset.range M, |g (j + 1) - g j|) := by ring

/-! ### Step 4: Bridge `theorem51_vaughan_split_repaired` to `theorem51TypeI` + boundary cut sum -/

private lemma coprime_two_iff_mod_two (n : ℕ) : n.Coprime 2 ↔ n % 2 = 1 := by
  rw [Nat.coprime_two_right, Nat.odd_iff]

private lemma reindex_fullInnerSupport {x : ℝ} {d : ℕ} (_hx : 0 < x)
    (hd1 : 1 ≤ d) (hdx : d ≤ ⌊x⌋₊) (hd_odd : d.Coprime 2)
    (h : ℕ → ℂ) (hzero : ∀ w : ℕ, ¬(x / 4 < (d : ℝ) * (w : ℝ) ∧ (d : ℝ) * (w : ℝ) < x) → h w = 0) :
    ∑ w ∈ fullInnerSupport x d, h w = ∑ j ∈ Finset.range (⌊x⌋₊ + 1), h (2 * j + 1) := by
  have hsub : fullInnerSupport x d ⊆ (Finset.range (⌊x⌋₊ + 1)).image (fun j => 2 * j + 1) := by
    intro w hw
    simp only [fullInnerSupport, eta0VaughanOpenOddPairs, Finset.mem_filter, Finset.mem_Ioc] at hw
    have hw_mod : w % 2 = 1 := (coprime_two_iff_mod_two w).mp hw.2.2.2.2.1
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨w / 2, by omega, by omega⟩
  rw [Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun a _ b _ hab => by omega)]
  · intro w hw1 hw2
    simp only [Finset.mem_image, Finset.mem_range] at hw1
    rcases hw1 with ⟨j, _, rfl⟩
    apply hzero
    intro ⟨hlo, hhi⟩
    apply hw2
    have hw_odd : (2 * j + 1).Coprime 2 := (coprime_two_iff_mod_two _).mpr (by omega)
    have hdw_le_x : ((d * (2 * j + 1) : ℕ) : ℝ) < x := by rw [Nat.cast_mul]; exact hhi
    have hdw_floor : d * (2 * j + 1) ≤ ⌊x⌋₊ := Nat.le_floor hdw_le_x.le
    have hw_floor : 2 * j + 1 ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hdw_floor
    simp only [fullInnerSupport, eta0VaughanOpenOddPairs, Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, hw_floor⟩, Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hdx⟩,
      Finset.mem_Ioc.mpr ⟨by omega, hw_floor⟩⟩, hdw_floor, hd_odd, hw_odd, ?_, ?_⟩
    · rw [Nat.cast_mul]; exact hlo
    · rw [Nat.cast_mul]; exact hhi

private lemma fullInnerSupport_eq_tsum_typeI {x alpha : ℝ} {d : ℕ} (hx : 0 < x)
    (hd1 : 1 ≤ d) (hdx : d ≤ ⌊x⌋₊) (hd_odd : d.Coprime 2) (cd : ℂ) :
    (∑ w ∈ fullInnerSupport x d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))) +
      cd * (Real.log (d : ℝ) : ℂ) *
        (∑ w ∈ fullInnerSupport x d, eta0VaughanTest x alpha (d * w)) =
    ∑' n : ℤ,
      (((Real.log ((2 * n + 1 : ℤ) : ℝ) : ℂ) + cd * (Real.log (d : ℝ) : ℂ)) *
        (eta0 ((d : ℝ) * ((2 * n + 1 : ℤ) : ℝ) / x) : ℂ)) *
        expCircle (alpha * (d : ℝ) * ((2 * n + 1 : ℤ) : ℝ)) := by
  let N : ℕ := ⌊x⌋₊ + 1
  have hN_gt : x < (N : ℝ) := by simp only [N]; push_cast; exact Nat.lt_floor_add_one x
  have htsum :
      (∑' n : ℤ,
        (((Real.log ((2 * n + 1 : ℤ) : ℝ) : ℂ) + cd * (Real.log (d : ℝ) : ℂ)) *
          (eta0 ((d : ℝ) * ((2 * n + 1 : ℤ) : ℝ) / x) : ℂ)) *
          expCircle (alpha * (d : ℝ) * ((2 * n + 1 : ℤ) : ℝ))) =
      ∑ j ∈ Finset.range N,
        ((Real.log ((2 * j + 1 : ℕ) : ℝ) : ℂ) + cd * (Real.log (d : ℝ) : ℂ)) *
          eta0VaughanTest x alpha (d * (2 * j + 1)) := by
    let S : Finset ℤ := (Finset.range N).image (fun j : ℕ => (j : ℤ))
    have hzero : ∀ n : ℤ, n ∉ S →
        (((Real.log ((2 * n + 1 : ℤ) : ℝ) : ℂ) + cd * (Real.log (d : ℝ) : ℂ)) *
          (eta0 ((d : ℝ) * ((2 * n + 1 : ℤ) : ℝ) / x) : ℂ)) *
          expCircle (alpha * (d : ℝ) * ((2 * n + 1 : ℤ) : ℝ)) = 0 := by
      intro n hn
      have heta : eta0 ((d : ℝ) * ((2 * n + 1 : ℤ) : ℝ) / x) = 0 := by
        by_cases hneg : n < 0
        · apply eta0_eq_zero_of_le_quarter
          have h2n : ((2 * n + 1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≤ 0)
          have hdn : (d : ℝ) * ((2 * n + 1 : ℤ) : ℝ) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg d) h2n
          have hdiv : (d : ℝ) * ((2 * n + 1 : ℤ) : ℝ) / x ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg hdn hx.le
          linarith
        · push Not at hneg
          have hge : (N : ℤ) ≤ n := by
            by_contra hlt; push Not at hlt
            apply hn
            simp only [S, Finset.mem_image, Finset.mem_range]
            exact ⟨n.toNat, by omega, Int.toNat_of_nonneg hneg⟩
          apply eta0_eq_zero_of_one_le
          rw [one_le_div hx]
          have hd1r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
          have hnr : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
          have h2n : ((2 * n + 1 : ℤ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
          rw [h2n]
          nlinarith
      rw [heta]; simp
    rw [tsum_eq_sum (s := S) hzero]
    simp only [S]
    rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw_odd : (2 * j + 1).Coprime 2 := (coprime_two_iff_mod_two _).mpr (by omega)
    have hdw_odd : (d * (2 * j + 1)).Coprime 2 := hd_odd.mul_left hw_odd
    simp only [eta0VaughanTest, if_pos hdw_odd]
    have hcast : ((2 * (j : ℤ) + 1 : ℤ) : ℝ) = ((2 * j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hmul1 : (d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / x = (((d * (2 * j + 1) : ℕ) : ℝ) / x) := by
      push_cast; ring
    have hmul2 : alpha * (d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) =
        alpha * ((d * (2 * j + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, hmul1, hmul2]
    ring
  rw [htsum]
  have h1 :
      (∑ j ∈ Finset.range N,
        ((Real.log ((2 * j + 1 : ℕ) : ℝ) : ℂ) + cd * (Real.log (d : ℝ) : ℂ)) *
          eta0VaughanTest x alpha (d * (2 * j + 1))) =
      (∑ j ∈ Finset.range N, (Real.log ((2 * j + 1 : ℕ) : ℝ) : ℂ) *
          eta0VaughanTest x alpha (d * (2 * j + 1))) +
      cd * (Real.log (d : ℝ) : ℂ) *
        (∑ j ∈ Finset.range N, eta0VaughanTest x alpha (d * (2 * j + 1))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have hzero_test : ∀ w : ℕ, ¬(x / 4 < (d : ℝ) * (w : ℝ) ∧ (d : ℝ) * (w : ℝ) < x) →
      eta0VaughanTest x alpha (d * w) = 0 := by
    intro w hw
    simp only [eta0VaughanTest]
    split_ifs
    · have heta : eta0 (((d * w : ℕ) : ℝ) / x) = 0 := by
        push_cast
        by_cases hle : (d : ℝ) * (w : ℝ) ≤ x / 4
        · exact eta0_eq_zero_of_le_quarter (by rw [div_le_iff₀ hx]; linarith)
        · push Not at hle
          have hge : x ≤ (d : ℝ) * (w : ℝ) := by
            by_contra hlt; push Not at hlt; exact hw ⟨hle, hlt⟩
          exact eta0_eq_zero_of_one_le (by rw [one_le_div hx]; exact hge)
      rw [heta]; simp
    · rfl
  have hS1 := reindex_fullInnerSupport hx hd1 hdx hd_odd
    (fun w => (Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))
    (fun w hw => by rw [hzero_test w hw, mul_zero])
  have hS0 := reindex_fullInnerSupport hx hd1 hdx hd_odd
    (fun w => eta0VaughanTest x alpha (d * w)) hzero_test
  rw [hS1, hS0]

/-! ### Step 5: Bounding the boundary cut sum `B_cut` -/

private noncomputable def cutSupport (x V : ℝ) (d : ℕ) : Finset ℕ :=
  (fullInnerSupport x d).filter fun w => w ≤ ⌊V⌋₊

private lemma norm_cut_inner_le {x alpha beta U V : ℝ} {a : ℤ} {q d : ℕ}
    (hx : 0 < x) (hV : 40 ≤ V) (hq : 100 ≤ q) (hUV : U * V ≤ (100 / 102 : ℝ) * q)
    (hUV2 : x = U * V ^ 2) (hphase : 4 * alpha = (a : ℝ) / q + beta)
    (hbeta : |beta| ≤ 1 / (q : ℝ) ^ 2) (ha : a = 1 ∨ a = -1)
    (hd : d ∈ theorem51Divisors U V) :
    ‖∑ w ∈ cutSupport x V d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))‖ ≤
      (85 / 10 : ℝ) * ((q : ℝ) / (d : ℝ)) * Real.log V := by
  have hd_mem := hd
  rw [theorem51Divisors, Finset.mem_filter, Finset.mem_Icc] at hd_mem
  have hd1 : 1 ≤ d := hd_mem.1.1
  have hd_le_UV : (d : ℝ) ≤ U * V := by
    have hUV_nn : 0 ≤ U * V := by
      have hVpos : 0 < V := by linarith
      have hUpos : 0 < U := by nlinarith [sq_pos_of_pos hVpos]
      positivity
    exact (Nat.cast_le.mpr hd_mem.1.2).trans (Nat.floor_le hUV_nn)
  have hd_odd : d.Coprime 2 := hd_mem.2
  have hVfloor_ge : 40 ≤ ⌊V⌋₊ := Nat.le_floor hV
  let M : ℕ := (⌊V⌋₊ - 1) / 2
  have hM_bound : 2 * M + 1 ≤ ⌊V⌋₊ := by omega
  have h2M1_le_V : ((2 * M + 1 : ℕ) : ℝ) ≤ V :=
    (Nat.cast_le.mpr hM_bound).trans (Nat.floor_le (by linarith))
  -- Reindex `cutSupport x V d` onto `Finset.range (M + 1)`
  have hsub : cutSupport x V d ⊆ (Finset.range (M + 1)).image (fun j => 2 * j + 1) := by
    intro w hw
    simp only [cutSupport, fullInnerSupport, eta0VaughanOpenOddPairs, Finset.mem_filter,
      Finset.mem_Ioc] at hw
    have hw_mod : w % 2 = 1 := (coprime_two_iff_mod_two w).mp hw.1.2.2.2.2.1
    have hw_le : w ≤ ⌊V⌋₊ := hw.2
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨w / 2, by omega, by omega⟩
  have hreindex :
      (∑ w ∈ cutSupport x V d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))) =
      ∑ j ∈ Finset.range (M + 1),
        ((Real.log ((2 * j + 1 : ℕ) : ℝ) : ℂ) * eta0VaughanTest x alpha (d * (2 * j + 1))) := by
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun j1 _ j2 _ h => by omega)]
    · intro w hw1 hw2
      simp only [Finset.mem_image, Finset.mem_range] at hw1
      rcases hw1 with ⟨j, hj, rfl⟩
      have hw_le : 2 * j + 1 ≤ ⌊V⌋₊ := by omega
      have hw_odd : (2 * j + 1).Coprime 2 := (coprime_two_iff_mod_two _).mpr (by omega)
      have hdw_odd : (d * (2 * j + 1)).Coprime 2 := hd_odd.mul_left hw_odd
      have hw_le_V : ((2 * j + 1 : ℕ) : ℝ) ≤ V :=
        (Nat.cast_le.mpr hw_le).trans (Nat.floor_le (by linarith))
      have hUV_nn : 0 ≤ U * V := by
        have hVpos : 0 < V := by linarith
        have hUpos : 0 < U := by nlinarith [hUV2, sq_pos_of_pos hVpos]
        positivity
      have hdw_le_x : (d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) ≤ x := by
        calc (d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) ≤ (U * V) * V := by gcongr
          _ = U * V ^ 2 := by ring
          _ = x := hUV2.symm
      have hdw_floor : d * (2 * j + 1) ≤ ⌊x⌋₊ := Nat.le_floor (by rw [Nat.cast_mul]; exact hdw_le_x)
      have hdx_floor : d ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_right d (by omega)) hdw_floor
      have hw_floor : 2 * j + 1 ≤ ⌊x⌋₊ := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hdw_floor
      have hnot_open : ¬(x / 4 < (d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) ∧
          (d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) < x) := by
        intro ⟨hlo, hhi⟩
        apply hw2
        simp only [cutSupport, fullInnerSupport, eta0VaughanOpenOddPairs, Finset.mem_filter,
          Finset.mem_Ioc]
        refine ⟨⟨⟨by omega, hw_floor⟩, Finset.mem_product.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hdx_floor⟩,
          Finset.mem_Ioc.mpr ⟨by omega, hw_floor⟩⟩, hdw_floor, hd_odd, hw_odd, ?_, ?_⟩, hw_le⟩
        · rw [Nat.cast_mul]; exact hlo
        · rw [Nat.cast_mul]; exact hhi
      have heta : eta0 (((d * (2 * j + 1) : ℕ) : ℝ) / x) = 0 := by
        rw [Nat.cast_mul]
        by_cases hle : (d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) ≤ x / 4
        · exact eta0_eq_zero_of_le_quarter (by rw [div_le_iff₀ hx]; linarith)
        · push Not at hle
          have hge : x ≤ (d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) := by
            by_contra hlt; push Not at hlt; exact hnot_open ⟨hle, hlt⟩
          exact eta0_eq_zero_of_one_le (by rw [one_le_div hx]; exact hge)
      simp only [eta0VaughanTest, if_pos hdw_odd, heta, Complex.ofReal_zero, mul_zero]
  rw [hreindex]
  -- Factor out `expCircle (alpha * d)` and write as `∑ g(j) * z^j`
  let L : ℕ → ℝ := fun j => Real.log ((2 * j + 1 : ℕ) : ℝ)
  let E : ℕ → ℝ := fun j => eta0 ((d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / x)
  let g : ℕ → ℝ := fun j => L j * E j
  let θ : ℝ := 2 * alpha * (d : ℝ)
  let z : ℂ := expCircle θ
  have hfactor :
      (∑ j ∈ Finset.range (M + 1),
        ((Real.log ((2 * j + 1 : ℕ) : ℝ) : ℂ) * eta0VaughanTest x alpha (d * (2 * j + 1)))) =
      expCircle (alpha * (d : ℝ)) * ∑ j ∈ Finset.range (M + 1), (g j : ℂ) * z ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw_odd : (2 * j + 1).Coprime 2 := (coprime_two_iff_mod_two _).mpr (by omega)
    have hdw_odd : (d * (2 * j + 1)).Coprime 2 := hd_odd.mul_left hw_odd
    simp only [eta0VaughanTest, if_pos hdw_odd, g, L, E, z, θ]
    have hphase_eq : alpha * ((d * (2 * j + 1) : ℕ) : ℝ) =
        alpha * (d : ℝ) + (2 * alpha * (d : ℝ)) * (j : ℕ) := by push_cast; ring
    have heta_arg : (((d * (2 * j + 1) : ℕ) : ℝ) / x) =
        (d : ℝ) * ((2 * j + 1 : ℕ) : ℝ) / x := by rw [Nat.cast_mul]
    rw [hphase_eq, exp_circle_add, exp_circle_mul_nat (2 * alpha * (d : ℝ)) j, heta_arg,
      Complex.ofReal_mul]
    ring
  rw [hfactor, norm_mul, norm_exp_circle, one_mul]
  -- Lower bound `‖z - 1‖`
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq100 : (100 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hθ_eq : θ = (a : ℝ) * (d : ℝ) / (2 * (q : ℝ)) + beta * (d : ℝ) / 2 := by
    dsimp [θ]
    have h2α : 2 * alpha = ((a : ℝ) / (q : ℝ) + beta) / 2 := by linarith
    rw [h2α]; ring
  have ha_abs : |(a : ℝ)| = 1 := by
    rcases ha with rfl | rfl <;> norm_num
  have hθ_lo : (99 / 200 : ℝ) * ((d : ℝ) / (q : ℝ)) ≤ |θ| := by
    rw [hθ_eq]
    have h1 : |(a : ℝ) * (d : ℝ) / (2 * (q : ℝ))| = (1 / 2 : ℝ) * ((d : ℝ) / (q : ℝ)) := by
      rw [abs_div, abs_mul, ha_abs, one_mul, abs_of_pos hdpos, abs_of_pos (by positivity)]
      ring
    have h2 : |beta * (d : ℝ) / 2| ≤ (d : ℝ) / (2 * (q : ℝ) ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos hdpos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |beta| * (d : ℝ) / 2 ≤ (1 / (q : ℝ) ^ 2) * (d : ℝ) / 2 := by gcongr
        _ = (d : ℝ) / (2 * (q : ℝ) ^ 2) := by ring
    have h3 : (d : ℝ) / (2 * (q : ℝ) ^ 2) ≤ (1 / 200 : ℝ) * ((d : ℝ) / (q : ℝ)) := by
      have : (1 / 200 : ℝ) * ((d : ℝ) / (q : ℝ)) = (d : ℝ) / (200 * (q : ℝ)) := by ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      have hq_sq : 200 * (q : ℝ) ≤ 2 * (q : ℝ) ^ 2 := by nlinarith only [hqpos, hq100]
      exact mul_le_mul_of_nonneg_left hq_sq hdpos.le
    have htri : |(a : ℝ) * (d : ℝ) / (2 * (q : ℝ))| - |beta * (d : ℝ) / 2| ≤
        |(a : ℝ) * (d : ℝ) / (2 * (q : ℝ)) + beta * (d : ℝ) / 2| := by
      have := abs_sub_abs_le_abs_add ((a : ℝ) * (d : ℝ) / (2 * (q : ℝ))) (beta * (d : ℝ) / 2)
      linarith
    linarith only [h1, h2, h3, htri]
  have hθ_hi : |θ| ≤ 1 / 2 := by
    rw [hθ_eq]
    have h1 : |(a : ℝ) * (d : ℝ) / (2 * (q : ℝ))| = (d : ℝ) / (2 * (q : ℝ)) := by
      rw [abs_div, abs_mul, ha_abs, one_mul, abs_of_pos hdpos, abs_of_pos (by positivity)]
    have h2 : |beta * (d : ℝ) / 2| ≤ (d : ℝ) / (2 * (q : ℝ) ^ 2) := by
      rw [abs_div, abs_mul, abs_of_pos hdpos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |beta| * (d : ℝ) / 2 ≤ (1 / (q : ℝ) ^ 2) * (d : ℝ) / 2 := by gcongr
        _ = (d : ℝ) / (2 * (q : ℝ) ^ 2) := by ring
    have hdq : (d : ℝ) / (q : ℝ) ≤ 100 / 102 := by
      rw [div_le_iff₀ hqpos]; linarith
    have h1' : (d : ℝ) / (2 * (q : ℝ)) ≤ 50 / 102 := by
      have : (d : ℝ) / (2 * (q : ℝ)) = ((d : ℝ) / (q : ℝ)) / 2 := by ring
      linarith
    have h2' : (d : ℝ) / (2 * (q : ℝ) ^ 2) ≤ 1 / 200 := by
      have : (d : ℝ) / (2 * (q : ℝ) ^ 2) = ((d : ℝ) / (q : ℝ)) / (2 * (q : ℝ)) := by ring
      rw [this, div_le_iff₀ (by positivity)]
      nlinarith
    calc |(a : ℝ) * (d : ℝ) / (2 * (q : ℝ)) + beta * (d : ℝ) / 2|
        ≤ |(a : ℝ) * (d : ℝ) / (2 * (q : ℝ))| + |beta * (d : ℝ) / 2| := abs_add_le _ _
      _ ≤ 50 / 102 + 1 / 200 := by linarith
      _ ≤ 1 / 2 := by norm_num
  have hz_norm : (99 / 50 : ℝ) * ((d : ℝ) / (q : ℝ)) ≤ ‖z - 1‖ := by
    have h4 := norm_exp_circle_sub_one_ge hθ_hi
    dsimp [z]
    linarith
  have hz_pos : 0 < ‖z - 1‖ := lt_of_lt_of_le (by positivity) hz_norm
  have hzne : z ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp hz_pos)
  -- Apply Abel summation
  have habel := abel_summation_geom g z (norm_exp_circle θ) hzne M
  -- Bound the product total variation `|g M| + ∑ |g(j+1) - g(j)| ≤ 12 * log 2 * log V`
  have hlogV_nn : 0 ≤ Real.log V := Real.log_nonneg (by linarith)
  have hL_nn : ∀ j, 0 ≤ L j := fun j => Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * j + 1))
  have hL_le : ∀ j ≤ M, L j ≤ Real.log V := fun j hj => by
    dsimp [L]
    apply Real.log_le_log (by positivity)
    calc ((2 * j + 1 : ℕ) : ℝ) ≤ ((2 * M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * M + 1)
      _ ≤ V := h2M1_le_V
  have hL_mono : ∀ j, L j ≤ L (j + 1) := fun j => by
    dsimp [L]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (by omega : 2 * j + 1 ≤ 2 * (j + 1) + 1)
  have hE_tv : E M + ∑ j ∈ Finset.range M, |E (j + 1) - E j| ≤ 8 * Real.log 2 := by
    have h := tv_unimodal (E := E) (M := M) (K := 4 * Real.log 2)
      (fun j _ => eta0_nonneg _) (fun j _ => eta0_le_four_log_two _)
      (eta0_grid_split hx hd1 M)
    linarith
  have hg_tv : |g M| + ∑ j ∈ Finset.range M, |g (j + 1) - g j| ≤ 12 * Real.log 2 * Real.log V := by
    have hgM : |g M| ≤ Real.log V * E M := by
      dsimp [g]
      rw [abs_mul, abs_of_nonneg (hL_nn M), abs_of_nonneg (eta0_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hL_le M le_rfl) (eta0_nonneg _)
    have hstep : ∀ j ∈ Finset.range M,
        |g (j + 1) - g j| ≤ Real.log V * |E (j + 1) - E j| + (4 * Real.log 2) * (L (j + 1) - L j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hid : g (j + 1) - g j = L (j + 1) * (E (j + 1) - E j) + (L (j + 1) - L j) * E j := by
        dsimp [g]; ring
      rw [hid]
      calc |L (j + 1) * (E (j + 1) - E j) + (L (j + 1) - L j) * E j|
          ≤ |L (j + 1) * (E (j + 1) - E j)| + |(L (j + 1) - L j) * E j| := abs_add_le _ _
        _ = L (j + 1) * |E (j + 1) - E j| + (L (j + 1) - L j) * E j := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hL_nn (j + 1)),
              abs_of_nonneg (sub_nonneg.mpr (hL_mono j)), abs_of_nonneg (eta0_nonneg _)]
        _ ≤ Real.log V * |E (j + 1) - E j| + (L (j + 1) - L j) * (4 * Real.log 2) := by
            gcongr
            · exact hL_le (j + 1) (by omega)
            · exact sub_nonneg.mpr (hL_mono j)
            · exact eta0_le_four_log_two _
        _ = Real.log V * |E (j + 1) - E j| + (4 * Real.log 2) * (L (j + 1) - L j) := by ring
    have hsum_g : (∑ j ∈ Finset.range M, |g (j + 1) - g j|) ≤
        Real.log V * (∑ j ∈ Finset.range M, |E (j + 1) - E j|) +
        (4 * Real.log 2) * (L M - L 0) := by
      calc (∑ j ∈ Finset.range M, |g (j + 1) - g j|)
          ≤ ∑ j ∈ Finset.range M,
              (Real.log V * |E (j + 1) - E j| + (4 * Real.log 2) * (L (j + 1) - L j)) :=
            Finset.sum_le_sum hstep
        _ = Real.log V * (∑ j ∈ Finset.range M, |E (j + 1) - E j|) +
            (4 * Real.log 2) * (∑ j ∈ Finset.range M, (L (j + 1) - L j)) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = Real.log V * (∑ j ∈ Finset.range M, |E (j + 1) - E j|) +
            (4 * Real.log 2) * (L M - L 0) := by
            rw [Finset.sum_range_sub L M]
    have hLM : L M - L 0 ≤ Real.log V := by
      have hL0 : L 0 = 0 := by simp [L]
      rw [hL0, sub_zero]
      exact hL_le M le_rfl
    have h4log2_nn : 0 ≤ 4 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
    calc |g M| + ∑ j ∈ Finset.range M, |g (j + 1) - g j|
        ≤ Real.log V * (E M + ∑ j ∈ Finset.range M, |E (j + 1) - E j|) +
          (4 * Real.log 2) * (L M - L 0) := by linarith
      _ ≤ Real.log V * (8 * Real.log 2) + (4 * Real.log 2) * Real.log V := by
          gcongr
      _ = 12 * Real.log 2 * Real.log V := by ring
  -- Combine `2 / ‖z - 1‖` and `12 * log 2 * log V`
  have hdiv_le : 2 / ‖z - 1‖ ≤ (100 / 99 : ℝ) * ((q : ℝ) / (d : ℝ)) := by
    rw [div_le_iff₀ hz_pos]
    have hmul : (100 / 99 : ℝ) * ((q : ℝ) / (d : ℝ)) * ((99 / 50 : ℝ) * ((d : ℝ) / (q : ℝ))) = 2 := by
      field_simp [hqpos.ne', hdpos.ne']; ring
    calc (2 : ℝ) = (100 / 99 : ℝ) * ((q : ℝ) / (d : ℝ)) * ((99 / 50 : ℝ) * ((d : ℝ) / (q : ℝ))) :=
          hmul.symm
      _ ≤ (100 / 99 : ℝ) * ((q : ℝ) / (d : ℝ)) * ‖z - 1‖ := by gcongr
  have h12log2 : 12 * Real.log 2 ≤ 84 / 10 := by linarith [log_two_lt]
  calc ‖∑ j ∈ Finset.range (M + 1), (g j : ℂ) * z ^ j‖
      ≤ (2 / ‖z - 1‖) * (|g M| + ∑ j ∈ Finset.range M, |g (j + 1) - g j|) := habel
    _ ≤ ((100 / 99 : ℝ) * ((q : ℝ) / (d : ℝ))) * (12 * Real.log 2 * Real.log V) := by
        gcongr
    _ ≤ ((100 / 99 : ℝ) * ((q : ℝ) / (d : ℝ))) * ((84 / 10 : ℝ) * Real.log V) := by
        gcongr
    _ = (840 / 99 : ℝ) * ((q : ℝ) / (d : ℝ)) * Real.log V := by ring
    _ ≤ (85 / 10 : ℝ) * ((q : ℝ) / (d : ℝ)) * Real.log V := by
        have : (0 : ℝ) ≤ ((q : ℝ) / (d : ℝ)) * Real.log V := by positivity
        nlinarith

/-! ### Step 6: Sum of `1 / d` over odd `d ∈ (A, 4 * A]` -/

private noncomputable def oddIoc (a b : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊b⌋₊).filter fun d => d.Coprime 2 ∧ a < (d : ℝ) ∧ (d : ℝ) ≤ b

private lemma oddIoc_card_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((oddIoc a b).card : ℝ) ≤ (b - a) / 2 + 1 := by
  let lo : ℕ := ⌊(a + 1) / 2⌋₊
  let hi : ℕ := ⌊(b + 1) / 2⌋₊
  have hsub : (oddIoc a b).image (fun d => d / 2) ⊆ Finset.Ico lo hi := by
    intro k hk
    simp only [Finset.mem_image, oddIoc, Finset.mem_filter, Finset.mem_Icc] at hk
    rcases hk with ⟨d, ⟨_, hd_odd, hda, hdb⟩, rfl⟩
    have hd_mod : d % 2 = 1 := (coprime_two_iff_mod_two d).mp hd_odd
    have hd_eq : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) + 1 := by
      have : d = 2 * (d / 2) + 1 := by omega
      exact_mod_cast this
    rw [Finset.mem_Ico]
    constructor
    · have h1 : (a + 1) / 2 < ((d / 2 + 1 : ℕ) : ℝ) := by push_cast; linarith
      have h2 : lo < d / 2 + 1 := (Nat.floor_lt (by linarith)).mpr h1
      omega
    · have h1 : ((d / 2 + 1 : ℕ) : ℝ) ≤ (b + 1) / 2 := by push_cast; linarith
      have h2 : d / 2 + 1 ≤ hi := Nat.le_floor h1
      omega
  have hinj : Set.InjOn (fun d : ℕ => d / 2) (oddIoc a b : Set ℕ) := by
    intro d1 hd1 d2 hd2 heq
    dsimp only at heq
    simp only [Finset.mem_coe, oddIoc, Finset.mem_filter] at hd1 hd2
    have h1 := (coprime_two_iff_mod_two d1).mp hd1.2.1
    have h2 := (coprime_two_iff_mod_two d2).mp hd2.2.1
    omega
  have hcard_nat : (oddIoc a b).card ≤ hi - lo := by
    calc (oddIoc a b).card = ((oddIoc a b).image (fun d => d / 2)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ico lo hi).card := Finset.card_le_card hsub
      _ = hi - lo := Nat.card_Ico lo hi
  have hlo_le_hi : lo ≤ hi := Nat.floor_mono (by linarith)
  have hhi_le : (hi : ℝ) ≤ (b + 1) / 2 := Nat.floor_le (by linarith)
  have hlo_gt : (a + 1) / 2 - 1 < (lo : ℝ) := by
    have := Nat.lt_floor_add_one ((a + 1) / 2)
    linarith
  calc ((oddIoc a b).card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    _ = (hi : ℝ) - (lo : ℝ) := Nat.cast_sub hlo_le_hi
    _ ≤ (b + 1) / 2 - ((a + 1) / 2 - 1) := by linarith
    _ = (b - a) / 2 + 1 := by ring

private lemma sum_inv_oddIoc_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∑ d ∈ oddIoc a b, (1 : ℝ) / (d : ℝ)) ≤ ((b - a) / 2 + 1) / a := by
  calc (∑ d ∈ oddIoc a b, (1 : ℝ) / (d : ℝ))
      ≤ ∑ _d ∈ oddIoc a b, (1 : ℝ) / a := Finset.sum_le_sum fun d hd => by
          simp only [oddIoc, Finset.mem_filter] at hd
          exact one_div_le_one_div_of_le ha hd.2.2.1.le
    _ = ((oddIoc a b).card : ℝ) * (1 / a) := by simp
    _ = ((oddIoc a b).card : ℝ) / a := by ring
    _ ≤ ((b - a) / 2 + 1) / a := by
          gcongr
          exact oddIoc_card_le ha.le hab

private lemma sum_union_le_add {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg (fun x _ => hf x)
  linarith

private lemma sum_inv_oddIoc_four_le {A : ℝ} (hA : 1000 ≤ A) :
    (∑ d ∈ oddIoc A (4 * A), (1 : ℝ) / (d : ℝ)) ≤ 84 / 100 := by
  have hApos : 0 < A := by linarith
  have hsub : oddIoc A (4 * A) ⊆
      ((oddIoc A (3 / 2 * A) ∪ oddIoc (3 / 2 * A) (2 * A)) ∪
        oddIoc (2 * A) (3 * A)) ∪ oddIoc (3 * A) (4 * A) := by
    intro d hd
    simp only [oddIoc, Finset.mem_filter, Finset.mem_Icc] at hd
    have hle : ∀ u v : ℝ, u < (d : ℝ) → (d : ℝ) ≤ v → d ∈ oddIoc u v := fun u v hu hv => by
      simp only [oddIoc, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hd.1.1, Nat.le_floor hv⟩, hd.2.1, hu, hv⟩
    simp only [Finset.mem_union]
    by_cases h1 : (d : ℝ) ≤ 3 / 2 * A
    · exact Or.inl (Or.inl (Or.inl (hle A (3 / 2 * A) hd.2.2.1 h1)))
    · push Not at h1
      by_cases h2 : (d : ℝ) ≤ 2 * A
      · exact Or.inl (Or.inl (Or.inr (hle (3 / 2 * A) (2 * A) h1 h2)))
      · push Not at h2
        by_cases h3 : (d : ℝ) ≤ 3 * A
        · exact Or.inl (Or.inr (hle (2 * A) (3 * A) h2 h3))
        · push Not at h3
          exact Or.inr (hle (3 * A) (4 * A) h3 hd.2.2.2)
  have hnonneg : ∀ d : ℕ, 0 ≤ (1 : ℝ) / (d : ℝ) := fun d => by positivity
  have h1 := sum_inv_oddIoc_le (a := A) (b := 3 / 2 * A) (by linarith) (by linarith)
  have h2 := sum_inv_oddIoc_le (a := 3 / 2 * A) (b := 2 * A) (by linarith) (by linarith)
  have h3 := sum_inv_oddIoc_le (a := 2 * A) (b := 3 * A) (by linarith) (by linarith)
  have h4 := sum_inv_oddIoc_le (a := 3 * A) (b := 4 * A) (by linarith) (by linarith)
  have hunion :
      (∑ d ∈ oddIoc A (4 * A), (1 : ℝ) / (d : ℝ)) ≤
        (∑ d ∈ oddIoc A (3 / 2 * A), (1 : ℝ) / (d : ℝ)) +
        (∑ d ∈ oddIoc (3 / 2 * A) (2 * A), (1 : ℝ) / (d : ℝ)) +
        (∑ d ∈ oddIoc (2 * A) (3 * A), (1 : ℝ) / (d : ℝ)) +
        (∑ d ∈ oddIoc (3 * A) (4 * A), (1 : ℝ) / (d : ℝ)) := by
    calc (∑ d ∈ oddIoc A (4 * A), (1 : ℝ) / (d : ℝ))
        ≤ ∑ d ∈ (((oddIoc A (3 / 2 * A) ∪ oddIoc (3 / 2 * A) (2 * A)) ∪
            oddIoc (2 * A) (3 * A)) ∪ oddIoc (3 * A) (4 * A)), (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => hnonneg d)
      _ ≤ (∑ d ∈ ((oddIoc A (3 / 2 * A) ∪ oddIoc (3 / 2 * A) (2 * A)) ∪
            oddIoc (2 * A) (3 * A)), (1 : ℝ) / (d : ℝ)) +
          (∑ d ∈ oddIoc (3 * A) (4 * A), (1 : ℝ) / (d : ℝ)) :=
          sum_union_le_add hnonneg
      _ ≤ ((∑ d ∈ (oddIoc A (3 / 2 * A) ∪ oddIoc (3 / 2 * A) (2 * A)), (1 : ℝ) / (d : ℝ)) +
          (∑ d ∈ oddIoc (2 * A) (3 * A), (1 : ℝ) / (d : ℝ))) +
          (∑ d ∈ oddIoc (3 * A) (4 * A), (1 : ℝ) / (d : ℝ)) :=
          add_le_add (sum_union_le_add hnonneg) le_rfl
      _ ≤ _ := add_le_add (add_le_add (sum_union_le_add hnonneg) le_rfl) le_rfl
  have hsum_rhs :
      ((3 / 2 * A - A) / 2 + 1) / A +
      ((2 * A - 3 / 2 * A) / 2 + 1) / (3 / 2 * A) +
      ((3 * A - 2 * A) / 2 + 1) / (2 * A) +
      ((4 * A - 3 * A) / 2 + 1) / (3 * A) = 5 / 6 + 5 / (2 * A) := by
    field_simp [hApos.ne']
    ring
  have hinvA : 5 / (2 * A) ≤ 5 / 2000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

/-! ### Step 7: Combining the repaired split, Type I/II bounds, and global algebra -/

private lemma bound_B_cut {x alpha beta U V : ℝ} {a : ℤ} {q : ℕ}
    (hx : 0 < x) (hV : 40 ≤ V) (hq : 100 ≤ q) (hA : 1000 ≤ x / (4 * V))
    (hUV : U * V ≤ (100 / 102 : ℝ) * q) (hUV2 : x = U * V ^ 2)
    (hphase : 4 * alpha = (a : ℝ) / q + beta) (hbeta : |beta| ≤ 1 / (q : ℝ) ^ 2)
    (ha : a = 1 ∨ a = -1) :
    (∑ d ∈ (theorem51Divisors U V).filter (fun d => ¬d ≤ ⌊U⌋₊),
      ‖∑ w ∈ cutSupport x V d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))‖) ≤
      8 * (q : ℝ) * Real.log V := by
  let A : ℝ := x / (4 * V)
  have hVpos : 0 < V := by linarith
  have h4A : 4 * A = U * V := by
    dsimp [A]
    have hUV_eq : x / V = U * V := by
      rw [hUV2]; field_simp [hVpos.ne']
    calc 4 * (x / (4 * V)) = x / V := by field_simp [hVpos.ne']
      _ = U * V := hUV_eq
  have hterm_zero : ∀ d ∈ (theorem51Divisors U V).filter (fun d => ¬d ≤ ⌊U⌋₊),
      d ∉ oddIoc A (4 * A) →
      ‖∑ w ∈ cutSupport x V d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))‖ = 0 := by
    intro d hd hnot
    simp only [Finset.mem_filter, theorem51Divisors, Finset.mem_Icc] at hd
    have hle_4A : (d : ℝ) ≤ 4 * A := by
      rw [h4A]
      have hUV_nn : 0 ≤ U * V := by rw [← h4A]; linarith
      exact (Nat.cast_le.mpr hd.1.1.2).trans (Nat.floor_le hUV_nn)
    have hd_le_A : (d : ℝ) ≤ A := by
      by_contra hgt
      push Not at hgt
      apply hnot
      simp only [oddIoc, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hd.1.1.1, Nat.le_floor hle_4A⟩, hd.1.2, hgt, hle_4A⟩
    have hempty : cutSupport x V d = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw
      simp only [cutSupport, fullInnerSupport, eta0VaughanOpenOddPairs, Finset.mem_filter] at hw
      have hdw_gt : x / 4 < (d : ℝ) * (w : ℝ) := by
        have := hw.1.2.2.2.2.2.1; push_cast at this; exact this
      have hw_le_V : (w : ℝ) ≤ V := (Nat.cast_le.mpr hw.2).trans (Nat.floor_le hVpos.le)
      have hdw_le : (d : ℝ) * (w : ℝ) ≤ x / 4 := by
        calc (d : ℝ) * (w : ℝ) ≤ A * V := by gcongr
          _ = x / 4 := by dsimp [A]; field_simp [hVpos.ne']
      linarith
    rw [hempty, Finset.sum_empty, norm_zero]
  have hsub_sum :
      (∑ d ∈ (theorem51Divisors U V).filter (fun d => ¬d ≤ ⌊U⌋₊),
        ‖∑ w ∈ cutSupport x V d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))‖) ≤
      ∑ d ∈ oddIoc A (4 * A), (85 / 10 : ℝ) * ((q : ℝ) / (d : ℝ)) * Real.log V := by
    let S0 := ((theorem51Divisors U V).filter (fun d => ¬d ≤ ⌊U⌋₊)) ∩ oddIoc A (4 * A)
    have heq_inter :
        (∑ d ∈ (theorem51Divisors U V).filter (fun d => ¬d ≤ ⌊U⌋₊),
          ‖∑ w ∈ cutSupport x V d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))‖) =
        ∑ d ∈ S0,
          ‖∑ w ∈ cutSupport x V d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))‖ := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro d hd hnot
      have hnot2 : d ∉ oddIoc A (4 * A) := fun h => hnot (Finset.mem_inter.mpr ⟨hd, h⟩)
      exact hterm_zero d hd hnot2
    rw [heq_inter]
    calc (∑ d ∈ S0,
            ‖∑ w ∈ cutSupport x V d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))‖)
        ≤ ∑ d ∈ S0, (85 / 10 : ℝ) * ((q : ℝ) / (d : ℝ)) * Real.log V :=
          Finset.sum_le_sum fun d hd =>
            norm_cut_inner_le hx hV hq hUV hUV2 hphase hbeta ha
              (Finset.mem_filter.mp (Finset.mem_inter.mp hd).1).1
      _ ≤ ∑ d ∈ oddIoc A (4 * A), (85 / 10 : ℝ) * ((q : ℝ) / (d : ℝ)) * Real.log V :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            (fun d _ _ => by
              have hlogV : 0 ≤ Real.log V := Real.log_nonneg (by linarith)
              positivity)
  have hfactor :
      (∑ d ∈ oddIoc A (4 * A), (85 / 10 : ℝ) * ((q : ℝ) / (d : ℝ)) * Real.log V) =
        (85 / 10 : ℝ) * (q : ℝ) * Real.log V * (∑ d ∈ oddIoc A (4 * A), (1 : ℝ) / (d : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hlogV_nn : 0 ≤ Real.log V := Real.log_nonneg (by linarith)
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  calc (∑ d ∈ (theorem51Divisors U V).filter (fun d => ¬d ≤ ⌊U⌋₊),
          ‖∑ w ∈ cutSupport x V d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x alpha (d * w))‖)
      ≤ (85 / 10 : ℝ) * (q : ℝ) * Real.log V * (∑ d ∈ oddIoc A (4 * A), (1 : ℝ) / (d : ℝ)) := by
        rw [← hfactor]; exact hsub_sum
    _ ≤ (85 / 10 : ℝ) * (q : ℝ) * Real.log V * (84 / 100 : ℝ) := by
        gcongr
        exact sum_inv_oddIoc_four_le hA
    _ = (714 / 100 : ℝ) * (q : ℝ) * Real.log V := by ring
    _ ≤ 8 * (q : ℝ) * Real.log V := by nlinarith [mul_nonneg hq_nn hlogV_nn]

private lemma part1_bound {x : ℝ} {q : ℕ} (hx : (10 : ℝ) ^ 20 ≤ x)
    (hq : 100 ≤ q) (hqx : (q : ℝ) ≤ x / 100) :
    (96 / Real.pi ^ 2) * (x / (x / (q : ℝ)) ^ 2) *
        Real.log (4 * x) * Real.log (4 * Real.exp 1 * (q : ℝ) / Real.pi) ≤
      9.73 * (x / (x / (q : ℝ)) ^ 2) * Real.log x ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq100 : (100 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let r : ℝ := x / (q : ℝ)
  have hr_ge : (100 : ℝ) ≤ r := by dsimp [r]; rw [le_div_iff₀ hqpos]; linarith
  have hr_pos : 0 < r := by linarith
  have hlogr_gt : (46 / 10 : ℝ) < Real.log r :=
    lt_of_lt_of_le log_hundred_gt (Real.log_le_log (by norm_num) hr_ge)
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hcoeff : 96 / Real.pi ^ 2 ≤ 9.73 := by
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith only [hpi]
  have hlog4x : Real.log (4 * x) ≤ Real.log x + 14 / 10 := by
    rw [Real.log_mul (by norm_num) hxpos.ne']
    linarith [log_four_lt]
  have hlogq : Real.log (4 * Real.exp 1 * (q : ℝ) / Real.pi) ≤ Real.log x - 33 / 10 := by
    have hsplit_q : 4 * Real.exp 1 * (q : ℝ) / Real.pi =
        (4 * Real.exp 1 / Real.pi) * (x / r) := by
      dsimp [r]; field_simp [Real.pi_ne_zero, hqpos.ne', hxpos.ne']
    rw [hsplit_q, Real.log_mul (by positivity) (by positivity),
      Real.log_div hxpos.ne' hr_pos.ne']
    linarith [log_four_e_div_pi_lt, hlogr_gt]
  have hlogq_nn : 0 ≤ Real.log (4 * Real.exp 1 * (q : ℝ) / Real.pi) := by
    apply Real.log_nonneg
    rw [one_le_div Real.pi_pos]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have he : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    nlinarith only [hpi, he, hq100]
  have hlog4x_nn : 0 ≤ Real.log (4 * x) := Real.log_nonneg (by linarith)
  have hprod_log :
      Real.log (4 * x) * Real.log (4 * Real.exp 1 * (q : ℝ) / Real.pi) ≤ Real.log x ^ 2 := by
    have h1 : 0 ≤ Real.log x - 33 / 10 := by linarith only [hlogq, hlogq_nn]
    calc Real.log (4 * x) * Real.log (4 * Real.exp 1 * (q : ℝ) / Real.pi)
        ≤ (Real.log x + 14 / 10) * (Real.log x - 33 / 10) := by
          nlinarith only [hlog4x, hlogq, hlogq_nn, hlog4x_nn, h1]
      _ ≤ Real.log x ^ 2 := by nlinarith only [hlogx_pos]
  have hfac_nn : 0 ≤ x / (x / (q : ℝ)) ^ 2 := by positivity
  calc (96 / Real.pi ^ 2) * (x / (x / (q : ℝ)) ^ 2) *
        Real.log (4 * x) * Real.log (4 * Real.exp 1 * (q : ℝ) / Real.pi)
      = (96 / Real.pi ^ 2) * (x / (x / (q : ℝ)) ^ 2) *
        (Real.log (4 * x) * Real.log (4 * Real.exp 1 * (q : ℝ) / Real.pi)) := by ring
    _ ≤ 9.73 * (x / (x / (q : ℝ)) ^ 2) * Real.log x ^ 2 := by gcongr

private lemma quad_part2_bound {t lin : ℝ} (ht : (46 / 10 : ℝ) ≤ t) (hlin : lin ≤ 27 / 10) :
    (1.1703 : ℝ) * (t + 2 / 100) ^ 2 + lin * (t + 2 / 100) + 1 / 10000 ≤
      1.2 * t * (t + 2.4) := by
  have htpos : 0 ≤ t + 2 / 100 := by linarith only [ht]
  have h1 : lin * (t + 2 / 100) ≤ (27 / 10 : ℝ) * (t + 2 / 100) :=
    mul_le_mul_of_nonneg_right hlin htpos
  have h2 : (1.1703 : ℝ) * (t + 2 / 100) ^ 2 + (27 / 10 : ℝ) * (t + 2 / 100) + 1 / 10000 ≤
      1.2 * t * (t + 2.4) := by
    nlinarith only [ht]
  linarith only [h1, h2]

private lemma part2_bound {x U V : ℝ} {q : ℕ}
    (hx : (10 : ℝ) ^ 20 ≤ x) (hq : 100 ≤ q) (hqx : (q : ℝ) ≤ x / 100)
    (hq3 : x ^ 2 ≤ (q : ℝ) ^ 3) (hq13 : (10 : ℝ) ^ 13 ≤ (q : ℝ))
    (hV_def : V = (102 / 100 : ℝ) * (x / (q : ℝ)))
    (hU_def : U = x / V ^ 2) :
    (0.1 * (x / Real.sqrt (q : ℝ)) + 0.39 * (x / Real.sqrt (x / (q : ℝ)))) *
        Real.log (x / (U * V)) * Real.log (V * x / U) +
      (0.55 * (x / Real.sqrt U) + 0.78 * (x / Real.sqrt V)) *
        Real.log (x / U) +
      8 * (q : ℝ) * Real.log V + 20.16 * Real.sqrt x ≤
    1.2 * (x / Real.sqrt (x / (q : ℝ))) * Real.log (x / (q : ℝ)) *
      (Real.log (x / (q : ℝ)) + 2.4) := by
  have hxpos : 0 < x := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  let r : ℝ := x / (q : ℝ)
  have hr_ge : (100 : ℝ) ≤ r := by dsimp [r]; rw [le_div_iff₀ hqpos]; linarith
  have hr_pos : 0 < r := by linarith
  have hVpos : 0 < V := by rw [hV_def]; positivity
  have hUpos : 0 < U := by rw [hU_def]; positivity
  have hV102 : 102 ≤ V := by rw [hV_def]; linarith
  have hUV2_eq : x = U * V ^ 2 := by rw [hU_def]; field_simp [hVpos.ne']
  have hr_cube_le : r ^ 3 ≤ x := by
    dsimp [r]
    rw [div_pow, div_le_iff₀ (pow_pos hqpos 3)]
    have : x ^ 3 = x * x ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hq3 hxpos.le
  let t : ℝ := Real.log r
  let s : ℝ := x / Real.sqrt r
  have ht46 : (46 / 10 : ℝ) ≤ t :=
    (lt_of_lt_of_le log_hundred_gt (Real.log_le_log (by norm_num) hr_ge)).le
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
  have hlog_xUV : Real.log (x / (U * V)) = Real.log V := by
    congr 1; rw [hUV2_eq]; field_simp [hVpos.ne', hUpos.ne']
  have hlog_VxU : Real.log (V * x / U) = 3 * Real.log V := by
    have h1 : V * x / U = V ^ 3 := by rw [hUV2_eq]; field_simp [hVpos.ne', hUpos.ne']
    rw [h1, Real.log_pow]; ring
  have hlog_xU : Real.log (x / U) = 2 * Real.log V := by
    have h1 : x / U = V ^ 2 := by rw [hUV2_eq]; field_simp [hVpos.ne', hUpos.ne']
    rw [h1, Real.log_pow]; ring
  have hlogV_le : Real.log V ≤ t + 2 / 100 := by
    rw [hV_def, Real.log_mul (by norm_num) hr_pos.ne']
    have h102 : Real.log (102 / 100 : ℝ) ≤ 2 / 100 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 102 / 100)
      linarith
    dsimp [t]; linarith
  have hlogV_nn : 0 ≤ Real.log V := Real.log_nonneg (by linarith)
  have hterm_q : x / Real.sqrt (q : ℝ) ≤ (1 / 1000 : ℝ) * s := by
    dsimp [s]
    rw [mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.mpr hqpos) hsr_pos]
    have hq2_ge : x * 10 ^ 6 ≤ (q : ℝ) ^ 2 := by
      have h3 : (x * 10 ^ 6) ^ 3 ≤ ((q : ℝ) ^ 2) ^ 3 := by
        have hpow : (x ^ 2) ^ 2 ≤ ((q : ℝ) ^ 3) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hq3 2
        have h18 : (10 : ℝ) ^ 18 ≤ x := by linarith
        calc (x * 10 ^ 6) ^ 3 = x ^ 3 * 10 ^ 18 := by ring
          _ ≤ x ^ 3 * x := by gcongr
          _ = (x ^ 2) ^ 2 := by ring
          _ ≤ ((q : ℝ) ^ 3) ^ 2 := hpow
          _ = ((q : ℝ) ^ 2) ^ 3 := by ring
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (by positivity) (by norm_num : 3 ≠ 0)
      linarith only [h3, this]
    have h1 : r * 10 ^ 6 ≤ (q : ℝ) := by
      dsimp [r]; rw [div_mul_eq_mul_div, div_le_iff₀ hqpos]; linarith only [hq2_ge]
    have hsq : Real.sqrt r * 1000 ≤ Real.sqrt (q : ℝ) := by
      have h2 : (Real.sqrt r * 1000) ^ 2 ≤ (Real.sqrt (q : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hr_pos.le, Real.sq_sqrt hqpos.le]
        linarith only [h1]
      nlinarith only [h2, Real.sqrt_nonneg r, Real.sqrt_nonneg (q : ℝ)]
    nlinarith only [hsq, hxpos]
  have hterm_V : x / Real.sqrt V ≤ s := by
    dsimp [s]
    apply div_le_div_of_nonneg_left hxpos.le hsr_pos
    apply Real.sqrt_le_sqrt
    rw [hV_def]; linarith
  have hterm_x : Real.sqrt x ≤ (1 / 10 ^ 6 : ℝ) * s := by
    dsimp [s]
    rw [mul_div_assoc', le_div_iff₀ hsr_pos]
    have hr_le : r ≤ x / (10 : ℝ) ^ 12 := by
      dsimp [r]; rw [div_le_div_iff₀ hqpos (by positivity)]
      have h12 : (10 : ℝ) ^ 12 ≤ (q : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_left h12 hxpos.le
    have hsq : (Real.sqrt x * Real.sqrt r) ^ 2 ≤ ((1 / 10 ^ 6 : ℝ) * x) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hxpos.le, Real.sq_sqrt hr_pos.le]
      have h1 : x * r ≤ x * (x / (10 : ℝ) ^ 12) := mul_le_mul_of_nonneg_left hr_le hxpos.le
      have h2 : x * (x / (10 : ℝ) ^ 12) = ((1 / 10 ^ 6 : ℝ) * x) ^ 2 := by ring
      linarith only [h1, h2]
    nlinarith only [hsq, Real.sqrt_nonneg x, Real.sqrt_nonneg r, hxpos]
  have hterm_U_eq : x / Real.sqrt U = (102 / 100 : ℝ) * r * Real.sqrt x := by
    have hsqU : Real.sqrt U = Real.sqrt x / V := by
      rw [hU_def, Real.sqrt_div hxpos.le, Real.sqrt_sq hVpos.le]
    rw [hsqU, hV_def]
    dsimp [r]
    have hsqx_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hxpos).ne'
    field_simp [hsqx_ne, hqpos.ne']
    rw [Real.sq_sqrt hxpos.le]
  have hterm_q_eq : (q : ℝ) = s / Real.sqrt r := by
    dsimp [s]
    rw [div_div, Real.mul_self_sqrt hr_pos.le]
    dsimp [r]
    field_simp [hqpos.ne', hxpos.ne']
  change (0.1 * (x / Real.sqrt (q : ℝ)) + 0.39 * s) *
      Real.log (x / (U * V)) * Real.log (V * x / U) +
    (0.55 * (x / Real.sqrt U) + 0.78 * (x / Real.sqrt V)) *
      Real.log (x / U) +
    8 * (q : ℝ) * Real.log V + 20.16 * Real.sqrt x ≤
    1.2 * s * t * (t + 2.4)
  rw [hlog_xUV, hlog_VxU, hlog_xU]
  have hT2a :
      (0.1 * (x / Real.sqrt (q : ℝ)) + 0.39 * s) * Real.log V * (3 * Real.log V) ≤
        1.1703 * (t + 2 / 100) ^ 2 * s := by
    have h1 : 0.1 * (x / Real.sqrt (q : ℝ)) + 0.39 * s ≤ 0.3901 * s := by linarith only [hterm_q]
    have h3 : Real.log V ^ 2 ≤ (t + 2 / 100) ^ 2 := pow_le_pow_left₀ hlogV_nn hlogV_le 2
    rw [show (0.1 * (x / Real.sqrt (q : ℝ)) + 0.39 * s) * Real.log V * (3 * Real.log V) =
        (0.1 * (x / Real.sqrt (q : ℝ)) + 0.39 * s) * (3 * Real.log V ^ 2) by ring]
    calc (0.1 * (x / Real.sqrt (q : ℝ)) + 0.39 * s) * (3 * Real.log V ^ 2)
        ≤ (0.3901 * s) * (3 * (t + 2 / 100) ^ 2) := by gcongr
      _ = 1.1703 * (t + 2 / 100) ^ 2 * s := by ring
  have hT4a : 20.16 * Real.sqrt x ≤ (1 / 10000 : ℝ) * s := by linarith only [hterm_x, hs_pos]
  by_cases hr6 : r ≤ 10 ^ 6
  · have hU_caseA : x / Real.sqrt U ≤ (102 / 1000 : ℝ) * s := by
      rw [hterm_U_eq]
      dsimp [s]
      rw [show (102 / 1000 : ℝ) * (x / Real.sqrt r) = ((102 / 1000 : ℝ) * x) / Real.sqrt r by ring,
        le_div_iff₀ hsr_pos]
      have hr3 : r ^ 3 ≤ (1 / 100 : ℝ) * x := by
        have h1 : r ^ 3 ≤ ((10 : ℝ) ^ 6) ^ 3 := pow_le_pow_left₀ hr_pos.le hr6 3
        have h2 : ((10 : ℝ) ^ 6) ^ 3 = (10 : ℝ) ^ 18 := by norm_num
        linarith only [h1, h2, hx]
      have hsq : (r * Real.sqrt x * Real.sqrt r) ^ 2 ≤ ((1 / 10 : ℝ) * x) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hxpos.le, Real.sq_sqrt hr_pos.le]
        have hmul : r ^ 2 * x * r = x * r ^ 3 := by ring
        have h1 : x * r ^ 3 ≤ x * ((1 / 100 : ℝ) * x) := mul_le_mul_of_nonneg_left hr3 hxpos.le
        have h2 : x * ((1 / 100 : ℝ) * x) = ((1 / 10 : ℝ) * x) ^ 2 := by ring
        linarith only [hmul, h1, h2]
      have hlin : r * Real.sqrt x * Real.sqrt r ≤ (1 / 10 : ℝ) * x := by
        nlinarith only [hsq, Real.sqrt_nonneg x, Real.sqrt_nonneg r, hr_pos, hxpos]
      have hre : (102 / 100 : ℝ) * r * Real.sqrt x * Real.sqrt r =
          (102 / 100 : ℝ) * (r * Real.sqrt x * Real.sqrt r) := by ring
      linarith only [hlin, hre]
    have hq_caseA : (q : ℝ) ≤ (1 / 10 : ℝ) * s := by
      rw [hterm_q_eq, div_le_iff₀ hsr_pos]
      have h10 : (10 : ℝ) ≤ Real.sqrt r := by
        rw [Real.le_sqrt (by norm_num) hr_pos.le]; linarith only [hr_ge]
      nlinarith only [h10, hs_pos]
    have hlin_sum :
        (0.55 * (x / Real.sqrt U) + 0.78 * (x / Real.sqrt V)) * (2 * Real.log V) +
          8 * (q : ℝ) * Real.log V ≤
        (2.5 : ℝ) * (t + 2 / 100) * s := by
      have h1 : (0.55 * (x / Real.sqrt U) + 0.78 * (x / Real.sqrt V)) * (2 * Real.log V) +
          8 * (q : ℝ) * Real.log V =
          (1.1 * (x / Real.sqrt U) + 1.56 * (x / Real.sqrt V) + 8 * (q : ℝ)) * Real.log V := by ring
      rw [h1]
      have h2 : 1.1 * (x / Real.sqrt U) + 1.56 * (x / Real.sqrt V) + 8 * (q : ℝ) ≤ 2.5 * s := by
        linarith only [hU_caseA, hterm_V, hq_caseA, hs_pos]
      calc (1.1 * (x / Real.sqrt U) + 1.56 * (x / Real.sqrt V) + 8 * (q : ℝ)) * Real.log V
          ≤ (2.5 * s) * (t + 2 / 100) := by gcongr
        _ = 2.5 * (t + 2 / 100) * s := by ring
    have hqA := mul_le_mul_of_nonneg_right (quad_part2_bound ht46 (lin := 2.5) (by norm_num)) hs_pos.le
    have hrhs_eq : 1.2 * t * (t + 2.4) * s = 1.2 * s * t * (t + 2.4) := by ring
    linarith only [hT2a, hT4a, hlin_sum, hqA, hrhs_eq]
  · push Not at hr6
    have hU_caseB : x / Real.sqrt U ≤ (102 / 100 : ℝ) * s := by
      rw [hterm_U_eq]
      dsimp [s]
      rw [show (102 / 100 : ℝ) * (x / Real.sqrt r) = ((102 / 100 : ℝ) * x) / Real.sqrt r by ring,
        le_div_iff₀ hsr_pos]
      have hsq : (r * Real.sqrt x * Real.sqrt r) ^ 2 ≤ x ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hxpos.le, Real.sq_sqrt hr_pos.le]
        have hmul : r ^ 2 * x * r = x * r ^ 3 := by ring
        have h1 : x * r ^ 3 ≤ x * x := mul_le_mul_of_nonneg_left hr_cube_le hxpos.le
        have h2 : x * x = x ^ 2 := by ring
        linarith only [hmul, h1, h2]
      have hlin : r * Real.sqrt x * Real.sqrt r ≤ x := by
        nlinarith only [hsq, Real.sqrt_nonneg x, Real.sqrt_nonneg r, hr_pos, hxpos]
      have hre : (102 / 100 : ℝ) * r * Real.sqrt x * Real.sqrt r =
          (102 / 100 : ℝ) * (r * Real.sqrt x * Real.sqrt r) := by ring
      linarith only [hlin, hre]
    have hq_caseB : (q : ℝ) ≤ (1 / 1000 : ℝ) * s := by
      rw [hterm_q_eq, div_le_iff₀ hsr_pos]
      have h1000 : (1000 : ℝ) ≤ Real.sqrt r := by
        rw [Real.le_sqrt (by norm_num) hr_pos.le]; linarith only [hr6]
      nlinarith only [h1000, hs_pos]
    have hlin_sum :
        (0.55 * (x / Real.sqrt U) + 0.78 * (x / Real.sqrt V)) * (2 * Real.log V) +
          8 * (q : ℝ) * Real.log V ≤
        (2.7 : ℝ) * (t + 2 / 100) * s := by
      have h1 : (0.55 * (x / Real.sqrt U) + 0.78 * (x / Real.sqrt V)) * (2 * Real.log V) +
          8 * (q : ℝ) * Real.log V =
          (1.1 * (x / Real.sqrt U) + 1.56 * (x / Real.sqrt V) + 8 * (q : ℝ)) * Real.log V := by ring
      rw [h1]
      have h2 : 1.1 * (x / Real.sqrt U) + 1.56 * (x / Real.sqrt V) + 8 * (q : ℝ) ≤ 2.7 * s := by
        linarith only [hU_caseB, hterm_V, hq_caseB, hs_pos]
      calc (1.1 * (x / Real.sqrt U) + 1.56 * (x / Real.sqrt V) + 8 * (q : ℝ)) * Real.log V
          ≤ (2.7 * s) * (t + 2 / 100) := by gcongr
        _ = 2.7 * (t + 2 / 100) * s := by ring
    have hqB := mul_le_mul_of_nonneg_right (quad_part2_bound ht46 (lin := 2.7) (by norm_num)) hs_pos.le
    have hrhs_eq : 1.2 * t * (t + 2.4) * s = 1.2 * s * t * (t + 2.4) := by ring
    linarith only [hT2a, hT4a, hlin_sum, hqB, hrhs_eq]

theorem main_theorem (x α β : ℝ) (a : ℤ) (q q₀ : ℕ)
    (hx : (10 : ℝ) ^ 20 ≤ x)
    (hq : 100 ≤ q) (hqx : (q : ℝ) ≤ x / 100)
    (haq : Nat.Coprime a.natAbs q)
    (hα : 4 * α = (a : ℝ) / q + β)
    (hβ : |β| ≤ 1 / (q : ℝ) ^ 2)
    (hq₀ : ∀ p ∈ q₀.primeFactors, (p : ℝ) ≤ Real.sqrt x)
    (hlarge : x ^ (2 / 3 : ℝ) ≤ (q : ℝ)) (ha : a = 1 ∨ a = -1) :
    ‖smoothedExpSum eta0 q₀ x α‖ ≤
      9.73 * (x / (x / q) ^ 2) * Real.log x ^ 2
        + 1.2 * (x / Real.sqrt (x / q)) * Real.log (x / q) * (Real.log (x / q) + 2.4) := by
  have hxpos : 0 < x := by linarith
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq100 : (100 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hr_ge : (100 : ℝ) ≤ x / (q : ℝ) := by rw [le_div_iff₀ hqpos]; linarith
  have hr_pos : 0 < x / (q : ℝ) := by linarith
  have hlogr_pos : 0 < Real.log (x / (q : ℝ)) := Real.log_pos (by linarith)
  -- Case 0: q₀ = 0
  rcases Nat.eq_zero_or_pos q₀ with rfl | hq₀pos
  · have hzero : smoothedExpSum eta0 0 x α = 0 := by
      unfold smoothedExpSum
      have hterm : ∀ n : ℕ,
          (if n.Coprime 0 then (Λ n : ℂ) * expCircle (α * ↑n) * ↑(eta0 (↑n / x)) else 0) = 0 := by
        intro n
        split_ifs with hc
        · have hn1 : n = 1 := by simpa [Nat.Coprime] using hc
          subst hn1
          simp [ArithmeticFunction.vonMangoldt_apply_one]
        · rfl
      simp_rw [hterm]
      exact tsum_zero
    rw [hzero, norm_zero]
    positivity
  -- Case 1: 0 < q₀
  have haunit : a.natAbs = 1 := by rcases ha with rfl | rfl <;> rfl
  let r : ℝ := x / (q : ℝ)
  let V : ℝ := (102 / 100 : ℝ) * r
  let U : ℝ := x / V ^ 2
  have hVpos : 0 < V := by dsimp [V, r]; linarith
  have hV40 : 40 ≤ V := by dsimp [V, r]; linarith
  have hq3 : x ^ 2 ≤ (q : ℝ) ^ 3 := by
    have h1 : (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) ≤ (q : ℝ) ^ (3 : ℕ) :=
      pow_le_pow_left₀ (Real.rpow_nonneg hxpos.le _) hlarge 3
    have h2 : (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le]
      norm_num
    rw [h2] at h1
    exact h1
  have hr_cube_le : r ^ 3 ≤ x := by
    dsimp [r]
    rw [div_pow, div_le_iff₀ (pow_pos hqpos 3)]
    have : x ^ 3 = x * x ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hq3 hxpos.le
  have hq_ge_1e13 : (10 : ℝ) ^ 13 ≤ (q : ℝ) := by
    have hq3' : (10 : ℝ) ^ 39 < (q : ℝ) ^ 3 := by
      have hx2 : ((10 : ℝ) ^ 20) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by positivity) hx 2
      have hnum : (10 : ℝ) ^ 39 < ((10 : ℝ) ^ 20) ^ 2 := by norm_num
      linarith only [hq3, hx2, hnum]
    by_contra hlt
    push Not at hlt
    have hpow : (q : ℝ) ^ 3 < ((10 : ℝ) ^ 13) ^ 3 := pow_lt_pow_left₀ hlt hqpos.le (by norm_num)
    have hnum : ((10 : ℝ) ^ 13) ^ 3 = (10 : ℝ) ^ 39 := by norm_num
    linarith only [hq3', hpow, hnum]
  have hUV_eq : U * V = (100 / 102 : ℝ) * (q : ℝ) := by
    dsimp [U, V, r]; field_simp [hqpos.ne', hxpos.ne']
  have hUV2_eq : x = U * V ^ 2 := by
    dsimp [U]; field_simp [hVpos.ne']
  have hU_ge_1e5 : (10 : ℝ) ^ 5 ≤ U := by
    have hr_le_x13 : r ^ 2 * (10 : ℝ) ^ 6 ≤ x := by
      by_cases hr6 : r ≤ 10 ^ 6
      · have h1 : r ^ 2 ≤ ((10 : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ hr_pos.le hr6 2
        have h2 : ((10 : ℝ) ^ 6) ^ 2 * (10 : ℝ) ^ 6 = (10 : ℝ) ^ 18 := by norm_num
        nlinarith only [h1, h2, hx]
      · push Not at hr6
        have h1 : r ^ 2 * (10 : ℝ) ^ 6 ≤ r ^ 2 * r :=
          mul_le_mul_of_nonneg_left (le_of_lt hr6) (sq_nonneg r)
        have h2 : r ^ 2 * r = r ^ 3 := by ring
        linarith only [h1, h2, hr_cube_le]
    dsimp [U, V]
    rw [le_div_iff₀ (sq_pos_of_pos (by positivity))]
    have h1 : (10 : ℝ) ^ 5 * ((102 / 100 : ℝ) * r) ^ 2 = (10404 / 100000 : ℝ) * (r ^ 2 * (10 : ℝ) ^ 6) := by
      ring
    rw [h1]
    nlinarith only [hr_le_x13, hxpos]
  have hU40 : 40 ≤ U := by linarith only [hU_ge_1e5]
  have hUx : U < x := by
    dsimp [U]
    rw [div_lt_iff₀ (sq_pos_of_pos hVpos)]
    have hV2 : (1 : ℝ) < V ^ 2 := by nlinarith only [hV40]
    nlinarith only [hxpos, hV2]
  have hVx : V < x := by
    dsimp [V, r]
    rw [show (102 / 100 : ℝ) * (x / (q : ℝ)) = ((102 / 100 : ℝ) * x) / (q : ℝ) by ring,
      div_lt_iff₀ hqpos]
    nlinarith only [hxpos, hq100]
  have hUVx : U * V ≤ x / 4 := by rw [hUV_eq]; linarith only [hqx, hqpos]
  have hUV2 : x ≤ U * V ^ 2 := hUV2_eq.le
  have hUVq : U * V < (q : ℝ) - 1 := by rw [hUV_eq]; linarith only [hq100]
  have hA1000 : (1000 : ℝ) ≤ x / (4 * V) := by
    have heq : x / (4 * V) = (100 / 408 : ℝ) * (q : ℝ) := by
      dsimp [V, r]; field_simp [hqpos.ne', hxpos.ne']; ring
    rw [heq]; linarith only [hq_ge_1e13]
  -- Apply repaired Vaughan split, Type I bound, Type II bound, and modulus transfer
  obtain ⟨c, hc, hsplit⟩ :=
    TaoFivePrimes.theorem51_vaughan_split_repaired x α U V hU40 hV40 hUx hVx hUVx hUV2
  have hrepaired_le :
      (∑ d ∈ theorem51Divisors U V, ‖
        (if d ≤ ⌊U⌋₊
          then ∑ w ∈ fullInnerSupport x d,
                 ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x α (d * w))
          else ∑ w ∈ transferredInnerSupport x V d,
                 ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x α (d * w)))
        + c d * (Real.log (d : ℝ) : ℂ) *
            (∑ w ∈ fullInnerSupport x d, eta0VaughanTest x α (d * w))‖) ≤
      theorem51TypeI x α U V c +
        ∑ d ∈ (theorem51Divisors U V).filter (fun d => ¬d ≤ ⌊U⌋₊),
          ‖∑ w ∈ cutSupport x V d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x α (d * w))‖ := by
    unfold theorem51TypeI
    have hcut_sum :
        (∑ d ∈ (theorem51Divisors U V).filter (fun d => ¬d ≤ ⌊U⌋₊),
          ‖∑ w ∈ cutSupport x V d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x α (d * w))‖) =
        ∑ d ∈ theorem51Divisors U V,
          if d ≤ ⌊U⌋₊ then (0 : ℝ) else
            ‖∑ w ∈ cutSupport x V d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x α (d * w))‖ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => by split_ifs <;> rfl
    rw [hcut_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_mem := hd
    rw [theorem51Divisors, Finset.mem_filter, Finset.mem_Icc] at hd_mem
    have hd1 : 1 ≤ d := hd_mem.1.1
    have hd_odd : d.Coprime 2 := hd_mem.2
    have hdx : d ≤ ⌊x⌋₊ := by
      have : (d : ℝ) ≤ x :=
        ((Nat.cast_le.mpr hd_mem.1.2).trans (Nat.floor_le (by positivity))).trans (by linarith only [hUVx, hxpos])
      exact Nat.le_floor this
    have hbridge := fullInnerSupport_eq_tsum_typeI (alpha := α) hxpos hd1 hdx hd_odd (c d)
    split_ifs with hdu
    · rw [add_zero, hbridge]
    · have hpart_w :
          (∑ w ∈ fullInnerSupport x d, ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x α (d * w))) =
          (∑ w ∈ transferredInnerSupport x V d,
              ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x α (d * w))) +
          (∑ w ∈ cutSupport x V d,
              ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x α (d * w))) := by
        dsimp [transferredInnerSupport, cutSupport]
        have heq_f : (fullInnerSupport x d).filter (fun w => ⌊V⌋₊ < w) =
            (fullInnerSupport x d).filter (fun w => ¬(w ≤ ⌊V⌋₊)) := by
          ext w; simp only [Finset.mem_filter, not_le]
        rw [heq_f, add_comm]
        exact (Finset.sum_filter_add_sum_filter_not (fullInnerSupport x d)
          (fun w => w ≤ ⌊V⌋₊) _).symm
      have hsub_eq :
          (∑ w ∈ transferredInnerSupport x V d,
              ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x α (d * w))) +
            c d * (Real.log (d : ℝ) : ℂ) *
              (∑ w ∈ fullInnerSupport x d, eta0VaughanTest x α (d * w)) =
          ((∑ w ∈ fullInnerSupport x d,
              ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x α (d * w))) +
            c d * (Real.log (d : ℝ) : ℂ) *
              (∑ w ∈ fullInnerSupport x d, eta0VaughanTest x α (d * w))) -
          (∑ w ∈ cutSupport x V d,
              ((Real.log (w : ℝ) : ℂ) * eta0VaughanTest x α (d * w))) := by
        rw [hpart_w]; ring
      rw [hsub_eq, hbridge]
      exact norm_sub_le _ _
  have hT1 := TaoFivePrimes.theorem51_typeI_bound x α β U V a q c hU40 hV40 hUVx hUVq
    haunit hc hα hβ
  have hT2 := TaoFivePrimes.theorem51_typeII_bound x α β U V a q (by omega) haq haunit
    hα hβ hU40 hV40 hUx hVx hUVx hUV2 hUVq
  have hBcut := bound_B_cut hxpos hV40 hq hA1000 hUV_eq.le hUV2_eq hα hβ ha
  have hmod := TaoFivePrimes.small_q_modulus_transfer_source_envelope x α q₀ hx hq₀pos hq₀
  have hnorm_q0 : ‖smoothedExpSum eta0 q₀ x α‖ ≤
      ‖smoothedExpSum eta0 2 x α‖ + 20.16 * Real.sqrt x := by
    have htri : ‖smoothedExpSum eta0 q₀ x α‖ - ‖smoothedExpSum eta0 2 x α‖ ≤
        ‖smoothedExpSum eta0 q₀ x α - smoothedExpSum eta0 2 x α‖ :=
      norm_sub_norm_le _ _
    linarith only [htri, hmod]
  have hP1 := part1_bound hx hq hqx
  have hP2 := part2_bound (U := U) (V := V) hx hq hqx hq3 hq_ge_1e13 rfl rfl
  linarith only [hnorm_q0, hsplit, hrepaired_le, hT1, hT2, hBcut, hP1, hP2]

end ExpSumLargeQUnitProof

theorem solution (x α β : ℝ) (a : ℤ) (q q₀ : ℕ)
    (hx : (10 : ℝ) ^ 20 ≤ x)
    (hq : 100 ≤ q) (hqx : (q : ℝ) ≤ x / 100)
    (haq : Nat.Coprime a.natAbs q)
    (hα : 4 * α = (a : ℝ) / q + β)
    (hβ : |β| ≤ 1 / (q : ℝ) ^ 2)
    (hq₀ : ∀ p ∈ q₀.primeFactors, (p : ℝ) ≤ Real.sqrt x)
    (hlarge : x ^ (2 / 3 : ℝ) ≤ (q : ℝ)) (ha : a = 1 ∨ a = -1) :
    ‖TaoFivePrimes.smoothedExpSum TaoFivePrimes.eta0 q₀ x α‖ ≤
      9.73 * (x / (x / q) ^ 2) * Real.log x ^ 2
        + 1.2 * (x / Real.sqrt (x / q)) * Real.log (x / q) * (Real.log (x / q) + 2.4) :=
  ExpSumLargeQUnitProof.main_theorem x α β a q q₀ hx hq hqx haq hα hβ hq₀ hlarge ha
