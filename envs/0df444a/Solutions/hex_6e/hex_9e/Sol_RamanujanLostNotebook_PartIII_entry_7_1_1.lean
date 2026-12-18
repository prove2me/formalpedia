-- Prove2me | solution 1 for RamanujanLostNotebook.PartIII.entry_7_1_1
-- status  : ACCEPTED   (prove)
-- author  : @soup
-- created : 2026-12-18T06:00:09.469282+00:00
-- url     : https://prove2.me/submissions/def0fe04-6f2e-4aa9-83bc-71663b63f4cc

import Mathlib
import Definitions.hex_ea.hex_11.Def_RamanujanLostNotebook_PartIII_ch07_deltaTrunc
import Definitions.hex_fc.hex_38.Def_RamanujanLostNotebook_PartIII_ch07_divisorSigma
import Definitions.hex_d7.hex_3e.Def_RamanujanLostNotebook_PartIII_ch07_eisensteinQTrunc
import Definitions.hex_fc.hex_8a.Def_RamanujanLostNotebook_PartIII_ch07_tau2

open RamanujanLostNotebook.PartIII

open Filter UpperHalfPlane MatrixGroups ModularForm EisensteinSeries
open scoped Topology

private def Matches (N : ℕ) (p : Polynomial ℤ) (f : PowerSeries ℂ) : Prop :=
  ∀ m ≤ N, f.coeff m = (p.coeff m : ℂ)

private lemma Matches.mul {N : ℕ} {p q : Polynomial ℤ} {f g : PowerSeries ℂ}
    (hp : Matches N p f) (hq : Matches N q g) : Matches N (p * q) (f * g) := by
  intro m hm
  rw [PowerSeries.coeff_mul, Polynomial.coeff_mul, Int.cast_sum]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [Int.cast_mul, hp _ (by omega), hq _ (by omega)]

open Polynomial in
private lemma delta_stable {m N M : ℕ} (hm : m ≤ N) (hN : N ≤ M) :
    (deltaTrunc M).coeff m = (deltaTrunc N).coeff m := by
  induction M, hN using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    have step (p : Polynomial ℤ) (a : ℕ) :
        (p * (1 - X ^ (M + 1)) ^ a).coeff m = p.coeff m := by
      induction a with
      | zero => simp
      | succ a ha =>
        rw [pow_succ, ← mul_assoc, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow',
          if_neg (by omega), sub_zero, ha]
    unfold deltaTrunc at *
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, step, ih]

-- The eta product converges locally uniformly, so the same holds after taking
-- the 24th power and multiplying by the local parameter.
open Polynomial in
private lemma delta_limit :
    TendstoLocallyUniformlyOn
      (fun N q ↦ eval q ((deltaTrunc N).map (Int.castRingHom ℂ)))
      (cuspFunction 1 discriminant) atTop (Metric.ball 0 1) := by
  have hP := multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn
    |>.tendstoLocallyUniformlyOn_finsetRange
  have hcont := differentiableOn_tprod_one_sub_pow.continuousOn
  have h (k : ℕ) : TendstoLocallyUniformlyOn
      (fun N q ↦ q * (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ k)
      (fun q ↦ q * (∏' i : ℕ, (1 - q ^ (i + 1))) ^ k)
      atTop (Metric.ball (0 : ℂ) 1) := by
    induction k with
    | zero =>
      simp only [pow_zero, mul_one]
      exact TendstoUniformlyOn.tendstoLocallyUniformlyOn
        (fun _ hu ↦ .of_forall fun _ _ _ ↦ refl_mem_uniformity hu)
    | succ k ih =>
      simp only [pow_succ, ← mul_assoc]
      exact ih.mul₀ hP (continuousOn_id.mul (hcont.pow k)) hcont
  refine ((h 24).congr_right ?_).congr ?_
  · intro q hq
    rw [discriminant_cuspFunction_eqOn hq]
    exact congrArg (q * ·)
      ((multipliable_one_sub_pow (q := q) (by simpa using hq)).tprod_pow 24).symm
  · intro N q _
    simp only [deltaTrunc, Polynomial.map_mul, map_X, Polynomial.map_prod,
      Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, eval_mul, eval_X, eval_prod,
      eval_pow, eval_sub, eval_one, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel, Finset.prod_pow, Nat.add_comm 1]

-- Differentiating the polynomial limits recovers their stabilized coefficients.
open Polynomial in
private lemma delta_matches (N : ℕ) :
    Matches N (deltaTrunc N) (qExpansion 1 discriminant) := by
  let p (M : ℕ) := (deltaTrunc M).map (Int.castRingHom ℂ)
  have h (m : ℕ) : TendstoLocallyUniformlyOn
      (fun M q ↦ eval q (derivative^[m] (p M)))
      (iteratedDeriv m (cuspFunction 1 discriminant)) atTop (Metric.ball 0 1) := by
    induction m with
    | zero => simpa only [iteratedDeriv_zero, Function.iterate_zero_apply] using delta_limit
    | succ m ih =>
      rw [iteratedDeriv_succ]
      refine (ih.deriv (.of_forall fun _ ↦ (Polynomial.differentiable _).differentiableOn)
        Metric.isOpen_ball).congr ?_
      intro M q _
      rw [Function.comp_apply, Polynomial.deriv, Function.iterate_succ_apply']
  intro m hm
  have ht := (h m).tendsto_at (Metric.mem_ball_self one_pos)
  have hc : Tendsto (fun M ↦ eval 0 (derivative^[m] (p M))) atTop
      (𝓝 ((m.factorial : ℂ) * ((deltaTrunc N).coeff m : ℂ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with M hM
    dsimp only [p]
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul, coeff_map, delta_stable hm hM]
    rfl
  have hfac : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  rw [qExpansion_coeff, tendsto_nhds_unique ht hc, inv_mul_cancel_left₀ hfac]

-- Check the recurrence on a finite table instead of expanding the recursive
-- definition of each Bernoulli number at every occurrence.
private def bernoulliTable : ℕ → ℚ
  | 0 => 1
  | 1 => 1 / 2
  | 2 => 1 / 6
  | 4 => -1 / 30
  | 6 => 1 / 42
  | 8 => -1 / 30
  | 10 => 5 / 66
  | 12 => -691 / 2730
  | 14 => 7 / 6
  | 16 => -3617 / 510
  | _ => 0

set_option maxHeartbeats 1200000 in
private lemma bernoulliTable_spec : ∀ n : Fin 17, bernoulliTable n.val =
    1 - ∑ i : Fin n.val, (n.val.choose i : ℚ) / ((n.val : ℚ) - i.val + 1) *
      bernoulliTable i.val := by decide +kernel

private lemma bernoulli_sixteen : bernoulli 16 = -3617 / 510 := by
  have h : ∀ n : ℕ, n < 17 → bernoulli' n = bernoulliTable n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      rw [bernoulli'_def', bernoulliTable_spec ⟨n, hn⟩]
      dsimp
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ih i i.isLt (i.isLt.trans hn)]
  rw [bernoulli_eq_bernoulli'_of_ne_one (by decide : 16 ≠ 1), h 16 (by decide)]
  rfl

private lemma sigma_cast (k n : ℕ) :
    (ArithmeticFunction.sigma k n : ℂ) = (divisorSigma k n : ℂ) := by
  simp [ArithmeticFunction.sigma_apply, divisorSigma]

open Polynomial in
private lemma Q_matches (N : ℕ) :
    Matches N (eisensteinQTrunc N) (qExpansion 1 E₄) := by
  intro m hm
  rw [E_qExpansion_coeff _ ⟨2, rfl⟩, eisensteinQTrunc, coeff_add, ← C_ofNat 240,
    coeff_C_mul, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, coeff_one, Finset.mem_Icc, hm, and_true]
  by_cases h : m = 0
  · simp [h]
  · norm_num [h, Nat.one_le_iff_ne_zero.mpr h,
      show _root_.bernoulli 4 = -1 / 30 by decide +kernel, sigma_cast]

local notation "E₁₆" => E (k := 16) (by decide)

-- Divide the cusp form E₁₆ - E₄⁴ by Δ. The quotient has weight four,
-- so its scalar relative to E₄ is determined by the first coefficient.
private lemma weight_sixteen :
    qExpansion 1 E₁₆ - (qExpansion 1 E₄) ^ 4 =
      (16320 / 3617 - 960 : ℂ) • (qExpansion 1 E₄ * qExpansion 1 discriminant) := by
  let f : ModularForm 𝒮ℒ 16 := E₁₆ - ModularForm.mcast (by decide) (E₄.pow 4)
  have hf : qExpansion 1 f = qExpansion 1 E₁₆ - (qExpansion 1 E₄) ^ 4 := by
    simp only [f, FunLike.coe_sub, coe_mcast,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have h4 : (qExpansion 1 E₄).coeff 0 = 1 := E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  have h0 : (qExpansion 1 f).coeff 0 = 0 := by
    rw [hf, map_sub, E_qExpansion_coeff_zero _ ⟨8, rfl⟩]
    simp only [PowerSeries.coeff_zero_eq_constantCoeff] at h4 ⊢
    rw [map_pow, h4, one_pow, sub_self]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' E₄ (E_ne_zero _ ⟨2, rfl⟩)).mp
    (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_four_rank_one)
    (CuspForm.discriminantEquiv (toCuspForm f h0))
  have h := qExpansion_eq_qExpansion_discriminant_mul f h0
  rw [hf, ← hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    mul_smul_comm, mul_comm] at h
  have hΔ : (qExpansion 1 discriminant).coeff 0 = 0 :=
    CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL
  have h1 : (qExpansion 1 E₁₆).coeff 1 = 16320 / 3617 := by
    norm_num [E_qExpansion_coeff _ ⟨8, rfl⟩, bernoulli_sixteen]
  have hc' := congrArg (PowerSeries.coeff 1) h
  norm_num [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ,
    -PowerSeries.coeff_zero_eq_constantCoeff, h4, hΔ, E₄_qExpansion_coeff_one,
    discriminant_qExpansion_coeff_one, h1, PowerSeries.coeff_smul] at hc'
  rw [h, ← hc']
  norm_num

theorem solution(n : ℕ) (hn : 0 < n) :
    (3617 : ℤ) ∣ tau2 n - divisorSigma 15 n := by
  have hQ := Q_matches n
  have hτ : (qExpansion 1 E₄ * qExpansion 1 discriminant).coeff n = (tau2 n : ℂ) :=
    (hQ.mul (delta_matches n)) n le_rfl
  have h4 : Matches n ((eisensteinQTrunc n) ^ 4) ((qExpansion 1 E₄) ^ 4) := by
    simp only [show (4 : ℕ) = 2 + 2 by rfl, pow_add, pow_two]
    exact (hQ.mul hQ).mul (hQ.mul hQ)
  have he := congrArg (PowerSeries.coeff n) weight_sixteen
  rw [map_sub, E_qExpansion_coeff _ ⟨8, rfl⟩, h4 n le_rfl, PowerSeries.coeff_smul,
    smul_eq_mul, hτ] at he
  norm_num [hn.ne', bernoulli_sixteen, sigma_cast] at he
  apply (show IsCoprime (3617 : ℤ) 16320 by norm_num).dvd_of_dvd_mul_left
  refine ⟨960 * tau2 n - ((eisensteinQTrunc n) ^ 4).coeff n, ?_⟩
  apply Int.cast_injective (α := ℂ)
  push_cast
  linear_combination -3617 * he
