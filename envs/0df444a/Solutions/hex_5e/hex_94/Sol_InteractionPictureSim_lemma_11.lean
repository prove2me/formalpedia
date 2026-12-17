-- Prove2me | solution 1 for InteractionPictureSim.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @Yivy Yu
-- created : 2026-12-17T02:15:44.723455+00:00
-- url     : https://prove2.me/submissions/4c9d42b4-f130-49fc-8489-1bdfb4e64de6

import Definitions.hex_bc.hex_a6.Def_InteractionPictureSim_Dyson
open scoped Matrix.Norms.L2Operator BigOperators Topology
open MeasureTheory Set Filter
noncomputable section
namespace InteractionPictureSim.DysonProof

variable {N : ℕ}

theorem norm_identity_le : ‖(1 : Mat N)‖ ≤ 1 := by
  cases N with
  | zero =>
    have hz : (1 : Mat 0) = 0 := by ext i; exact Fin.elim0 i
    simp [hz]
  | succ n => simp

theorem norm_le_max {H : ℝ → Mat N} {t : ℝ} (_ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ‖H s‖ ≤ maxNorm H t := by
  exact le_csSup ((isCompact_Icc.image_of_continuousOn hH.norm).bddAbove) ⟨s, hs, rfl⟩

theorem max_nonneg {H : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) : 0 ≤ maxNorm H t :=
  (norm_nonneg (H 0)).trans (norm_le_max ht hH ⟨le_rfl, ht⟩)

theorem dyson_continuous {H : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (n : ℕ) :
    ContinuousOn (dysonTerm H n) (Icc 0 t) := by
  induction n with
  | zero => simpa only [dysonTerm] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : Mat N)) (Icc 0 t))
  | succ n ih =>
    have hi : IntegrableOn (fun s => H s * dysonTerm H n s) (uIcc 0 t) := by
      rw [uIcc_of_le ht]
      exact ContinuousOn.integrableOn_Icc (hH.mul ih)
    simpa only [dysonTerm, uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval hi

def dysonPrefix (H : ℝ → Mat N) (n : ℕ) (s : ℝ) : Mat N :=
  ∑ k ∈ Finset.range n, (-Complex.I)^k • dysonTerm H k s

theorem partial_continuous {H : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (n : ℕ) :
    ContinuousOn (dysonPrefix H n) (Icc 0 t) := by
  exact continuousOn_finsetSum _ (fun k _ => (dyson_continuous ht hH k).const_smul ((-Complex.I)^k))

theorem partial_step {H : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 t) :
    dysonPrefix H (n+1) s = 1 + (-Complex.I) • ∫ r in 0..s, H r * dysonPrefix H n r := by
  have hint : (∫ r in 0..s, H r * dysonPrefix H n r) =
      ∑ k ∈ Finset.range n, (-Complex.I)^k • dysonTerm H (k+1) s := by
    simp only [dysonPrefix, Finset.mul_sum, mul_smul_comm]
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_smul, dysonTerm]
    · intro k _
      exact ContinuousOn.intervalIntegrable_of_Icc hs.1
        (((hH.mul (dyson_continuous ht hH k)).const_smul ((-Complex.I)^k)).mono
          (Icc_subset_Icc_right hs.2))
  rw [hint]
  simp only [dysonPrefix, Finset.sum_range_succ', pow_zero, dysonTerm, one_smul,
    Finset.smul_sum, smul_smul, ← pow_succ']
  exact add_comm _ _

theorem propagator_continuous {H U : ℝ → Mat N} {t : ℝ} (hU : IsPropagatorOn H t U) :
    ContinuousOn U (Icc 0 t) := fun s hs => (hU.2 s hs).continuousWithinAt

theorem propagator_bound {H U : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (hU : IsPropagatorOn H t U)
    {s : ℝ} (hs : s ∈ Icc 0 t) : ‖U s‖ ≤ Real.exp (maxNorm H t * s) := by
  have hd : ∀ x ∈ Ico 0 t,
      HasDerivWithinAt U (-(Complex.I • (H x * U x))) (Ici x) x := by
    intro x hx
    apply (hU.2 x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.2)] with y hy hyt
    exact ⟨hx.1.trans hy, hyt.le⟩
  have hh := norm_le_gronwallBound_of_norm_deriv_right_le
    (propagator_continuous hU) hd
    (show ‖U 0‖ ≤ (1 : ℝ) by rw [hU.1]; exact norm_identity_le)
    (K := maxNorm H t) (ε := 0) (fun x hx => by
      simp only [norm_neg, norm_smul, Complex.norm_I, one_mul, add_zero]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (norm_le_max ht hH ⟨hx.1, hx.2.le⟩) (norm_nonneg _))) s hs
  simpa only [gronwallBound_ε0, one_mul, sub_zero] using hh

theorem propagator_integral {H U : ℝ → Mat N} {t : ℝ} (_ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (hU : IsPropagatorOn H t U)
    {s : ℝ} (hs : s ∈ Icc 0 t) :
    U s = 1 + (-Complex.I) • ∫ r in 0..s, H r * U r := by
  have hint : IntervalIntegrable (fun r => (-Complex.I) • (H r * U r)) volume 0 s :=
    ContinuousOn.intervalIntegrable_of_Icc hs.1
      (((hH.mul (propagator_continuous hU)).const_smul (-Complex.I)).mono (Icc_subset_Icc_right hs.2))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1
    ((propagator_continuous hU).mono (Icc_subset_Icc_right hs.2))
    (fun r hr => by
      simpa only [neg_smul] using
        (hU.2 r ⟨hr.1.le, hr.2.le.trans hs.2⟩).hasDerivAt
          (Icc_mem_nhds hr.1 (hr.2.trans_le hs.2))) hint
  rw [intervalIntegral.integral_smul, hU.1] at he
  calc
    U s = (U s - 1) + 1 := by abel
    _ = (-Complex.I) • (∫ r in 0..s, H r * U r) + 1 := by rw [he]
    _ = _ := add_comm _ _

theorem remainder_step {H U : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (hU : IsPropagatorOn H t U)
    (n : ℕ) {s : ℝ} (hs : s ∈ Icc 0 t) :
    U s - dysonPrefix H (n+1) s =
      (-Complex.I) • ∫ r in 0..s, H r * (U r - dysonPrefix H n r) := by
  have hiU : IntervalIntegrable (fun r => H r * U r) volume 0 s :=
    ContinuousOn.intervalIntegrable_of_Icc hs.1
      ((hH.mul (propagator_continuous hU)).mono (Icc_subset_Icc_right hs.2))
  have hiP : IntervalIntegrable (fun r => H r * dysonPrefix H n r) volume 0 s :=
    ContinuousOn.intervalIntegrable_of_Icc hs.1
      ((hH.mul (partial_continuous ht hH n)).mono (Icc_subset_Icc_right hs.2))
  conv_lhs => rw [propagator_integral ht hH hU hs, partial_step ht hH n hs]
  rw [add_sub_add_left_eq_sub, ← smul_sub, ← intervalIntegral.integral_sub hiU hiP]
  congr 1
  apply intervalIntegral.integral_congr
  intro r _
  exact (mul_sub _ _ _).symm

theorem remainder_bound {H U : ℝ → Mat N} {t : ℝ} (ht : 0 ≤ t)
    (hH : ContinuousOn H (Icc 0 t)) (hU : IsPropagatorOn H t U) (n : ℕ) :
    ∀ s ∈ Icc 0 t, ‖U s - dysonPrefix H n s‖ ≤
      Real.exp (maxNorm H t * t) * (maxNorm H t * s)^n / n.factorial := by
  let A := maxNorm H t
  let C := Real.exp (A*t)
  have hA : 0 ≤ A := max_nonneg ht hH
  have hC : 0 ≤ C := (Real.exp_pos _).le
  change ∀ s ∈ Icc 0 t, ‖U s - dysonPrefix H n s‖ ≤ C*(A*s)^n/n.factorial
  induction n with
  | zero =>
    intro s hs
    simp only [dysonPrefix, Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact (propagator_bound ht hH hU hs).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left hs.2 hA))
  | succ n ih =>
    intro s hs
    rw [remainder_step ht hH hU n hs]
    simp only [norm_smul, norm_neg, Complex.norm_I, one_mul]
    calc
      _ ≤ ∫ r in 0..s, A * (C*(A*r)^n/n.factorial) := by
        apply intervalIntegral.norm_integral_le_of_norm_le hs.1
        · exact Filter.Eventually.of_forall (fun r hr =>
            (norm_mul_le _ _).trans (mul_le_mul
              (norm_le_max ht hH ⟨hr.1.le, hr.2.trans hs.2⟩)
              (ih r ⟨hr.1.le, hr.2.trans hs.2⟩)
              (norm_nonneg _) hA))
        · exact (continuous_const.mul (continuous_const.mul
            ((continuous_const.mul continuous_id).pow n) |>.div_const _)).intervalIntegrable 0 s
      _ = C*(A*s)^(n+1)/(n+1).factorial := by
        simp_rw [mul_pow]
        have hx (r : ℝ) : A*(C*(A^n*r^n)/n.factorial) =
            (A*C*A^n/n.factorial)*r^n := by ring
        simp_rw [hx]
        rw [intervalIntegral.integral_const_mul, integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
        field_simp

end InteractionPictureSim.DysonProof

open scoped Topology
namespace InteractionPictureSim.DysonProof

theorem logarithmic_precision (eps : ℝ) (heps : 0 < eps)
    (hsmall : eps ≤ (2 : ℝ)^(-Real.exp 1)) (K : ℕ)
    (hK : ⌈-1 + 2*Real.log (1/eps)/(Real.log (Real.log (1/eps))+1)⌉ ≤ (K : ℤ)) :
    2 ≤ K+1 ∧ 1 / ((K+1 : ℕ) : ℝ)^(K+1) ≤ eps := by
  let L := Real.log (1/eps)
  have hL : 1 ≤ L := by
    have hh := Real.log_le_log heps hsmall
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hh
    have hm : 1 ≤ Real.exp 1 * Real.log 2 := by
      calc
        1 = (2 : ℝ)*(1/2) := by norm_num
        _ ≤ Real.exp 1 * Real.log 2 := mul_le_mul Real.exp_one_gt_two.le
          (by linarith [Real.log_two_gt_d9]) (by norm_num) (Real.exp_pos _).le
    dsimp [L]
    rw [one_div, Real.log_inv]
    nlinarith
  have hLp : 0 < L := by linarith
  have hd : 0 < Real.log L+1 := by linarith [Real.log_nonneg hL]
  have hk : -1+2*L/(Real.log L+1) ≤ (K : ℝ) := by
    simpa only [Int.cast_natCast] using (Int.ceil_le.mp hK)
  have hn : 2*L/(Real.log L+1) ≤ ((K+1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hq : 2 ≤ 2*L/(Real.log L+1) := by
    apply (le_div_iff₀ hd).mpr
    nlinarith [Real.log_le_sub_one_of_pos hLp]
  have hn2 : 2 ≤ K+1 := by exact_mod_cast hq.trans hn
  have hnp : 0 < ((K+1 : ℕ) : ℝ) := by positivity
  let y := (Real.log L+1)/2
  have hy : 0 < y := by dsimp [y]; positivity
  have hquot : 0 < 2*L/(Real.log L+1) := by positivity
  have hlq : Real.log (2*L/(Real.log L+1)) = Real.log L-Real.log y := by
    rw [show 2*L/(Real.log L+1)=L/y by dsimp [y]; field_simp]
    exact Real.log_div hLp.ne' hy.ne'
  have hnlog : y ≤ Real.log (((K+1 : ℕ) : ℝ)) := by
    have hh := Real.log_le_log hquot hn
    rw [hlq] at hh
    have hylog := Real.log_le_sub_one_of_pos hy
    dsimp [y] at *
    linarith
  have hmul : L ≤ ((K+1 : ℕ) : ℝ) * Real.log (((K+1 : ℕ) : ℝ)) := by
    have hh := mul_le_mul_of_nonneg_right hn hy.le
    have heq : (2*L/(Real.log L+1))*y=L := by
      dsimp [y]
      field_simp
    rw [heq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hnlog hnp.le)
  have hexp := Real.exp_le_exp.mpr hmul
  have heq : Real.exp (((K+1 : ℕ) : ℝ)*Real.log (((K+1 : ℕ) : ℝ))) =
      (((K+1 : ℕ) : ℝ))^(K+1) := by
    rw [Real.exp_nat_mul, Real.exp_log hnp]
  rw [heq] at hexp
  have hLexp : Real.exp L = 1/eps := Real.exp_log (by positivity)
  rw [hLexp] at hexp
  refine ⟨hn2, ?_⟩
  apply (div_le_iff₀ (pow_pos hnp _)).mpr
  have hh := (div_le_iff₀ heps).mp hexp
  nlinarith

theorem scaled_factorial_bound (x : ℝ) (hx : 0 ≤ x) (hsmall : x ≤ Real.exp (-1))
    (n : ℕ) (hn : 2 ≤ n) :
    Real.exp x*x^n/n.factorial ≤ 1/(n : ℝ)^n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := by linarith
  have he : 0 < Real.exp 1 := Real.exp_pos _
  have hsqrt : Real.exp 1 ≤ Real.sqrt (2*Real.pi*n) := by
    apply Real.exp_one_lt_three.le.trans
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    have hh := mul_le_mul (show (3 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
      hn2 (by norm_num : (0 : ℝ) ≤ 2) Real.pi_pos.le
    nlinarith
  have hfac : Real.exp 1 * ((n : ℝ)/Real.exp 1)^n ≤ n.factorial :=
    (mul_le_mul_of_nonneg_right hsqrt (by positivity)).trans (Stirling.le_factorial_stirling n)
  have hpow := pow_le_pow_left₀ hx (show x ≤ 1/Real.exp 1 by
    simpa only [Real.exp_neg, one_div] using hsmall) n
  have hx1 : x ≤ 1 := hsmall.trans (Real.exp_le_one_iff.mpr (by norm_num))
  calc
    _ ≤ Real.exp 1*(1/Real.exp 1)^n/n.factorial :=
      div_le_div_of_nonneg_right (mul_le_mul (Real.exp_le_exp.mpr hx1) hpow
        (pow_nonneg hx _) he.le) (by positivity)
    _ ≤ 1/(n : ℝ)^n := by
      apply (div_le_div_iff₀ (by positivity : (0 : ℝ) < n.factorial) (pow_pos hnp n)).mpr
      have hh : Real.exp 1*(1/Real.exp 1)^n*(n : ℝ)^n =
          Real.exp 1*((n : ℝ)/Real.exp 1)^n := by
        simp only [div_pow, one_pow]
        ring
      simpa only [hh, one_mul] using hfac

end InteractionPictureSim.DysonProof

open InteractionPictureSim

/-- **Lemma 11** (Appendix A, p. 17), corrected: `max_s ‖H(s)‖ t ≤ 1/e` in place of the printed
`ln 2` (false as printed). Let `H : ℝ → ℂ^{N×N}` be differentiable on `[0, t]`, `t ≥ 0`, and let
`U` be the time-ordered exponential `T e^{−i∫_0^s H}` on `[0, t]` (`U 0 = 1`, `U' = −iHU`). For every
`ε₁ ∈ (0, 2^{−e}]`, if `max_{s∈[0,t]} ‖H(s)‖ · t ≤ 1/e` and the integer `K` satisfies
`K ≥ ⌈−1 + 2 ln(1/ε₁) / (ln ln(1/ε₁) + 1)⌉`, then
`‖U(t) − Σ_{k=0}^K (−i)^k D_k‖ ≤ ε₁` in spectral norm. -/
theorem solution {N : ℕ} (H : ℝ → Mat N) (t : ℝ) (ht : 0 ≤ t)
    (hH : DifferentiableOn ℝ H (Set.Icc 0 t)) (U : ℝ → Mat N) (hU : IsPropagatorOn H t U)
    (ε₁ : ℝ) (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ (2 : ℝ) ^ (-Real.exp 1))
    (hαt : maxNorm H t * t ≤ Real.exp (-1))
    (K : ℕ) (hK : ⌈-1 + 2 * Real.log (1 / ε₁) / (Real.log (Real.log (1 / ε₁)) + 1)⌉ ≤ (K : ℤ)) :
    ‖U t - ∑ k ∈ Finset.range (K + 1), (-Complex.I) ^ k • dysonTerm H k t‖ ≤ ε₁ := by
  obtain ⟨hn, hprecision⟩ := DysonProof.logarithmic_precision ε₁ hε₁ hε₁' K hK
  calc
    _ ≤ Real.exp (maxNorm H t*t)*(maxNorm H t*t)^(K+1)/(K+1).factorial := by
      simpa only [DysonProof.dysonPrefix] using
        DysonProof.remainder_bound ht hH.continuousOn hU (K+1) t ⟨ht,le_rfl⟩
    _ ≤ 1/((K+1 : ℕ) : ℝ)^(K+1) :=
      DysonProof.scaled_factorial_bound _
        (mul_nonneg (DysonProof.max_nonneg ht hH.continuousOn) ht) hαt (K+1) hn
    _ ≤ ε₁ := hprecision

