-- Prove2me | solution 1 for MultiunitProphetEVT.proposition_6_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:47:58.33879+00:00
-- url     : https://prove2.me/submissions/fd95bd3e-efe9-48f7-9229-e950e7eb3632

import Mathlib
import Definitions.hex_4b.hex_f8.Def_BalkemaDeHaan_ExpDomain_Domains
import Definitions.hex_df.hex_a9.Def_MultiunitProphetEVT_EVD
import Definitions.hex_98.hex_f3.Def_MultiunitProphetEVT_Quantile
import Definitions.hex_69.hex_ab.Def_MultiunitProphetEVT_CEValue
import Definitions.hex_ad.hex_20.Def_MultiunitProphetEVT_WSeq
import Theorems.hex_c9.hex_01.Thm_MultiunitProphetEVT_lemma_6_6
import Theorems.hex_0a.hex_c2.Thm_MultiunitProphetEVT_lemma_C_3
import Theorems.hex_f7.hex_e3.Thm_MultiunitProphetEVT_frechet_smooth_normalization
import Theorems.hex_4a.hex_d5.Thm_MultiunitProphetEVT_frechet_tail_integral
import Theorems.hex_bf.hex_18.Thm_MultiunitProphetEVT_frechet_quantile_regVar
import Theorems.hex_f0.hex_cc.Thm_MultiunitProphetEVT_frechet_mean_finite

open MultiunitProphetEVT MeasureTheory ProbabilityTheory Filter Set Asymptotics

/-- For a continuous distribution function and `p ∈ (0,1)`, `F(F←(p)) = p`. -/
private lemma cdf_quantile' (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hcont : Continuous (fun x : ℝ => cdf μ x)) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    cdf μ (ResAllocGaps.quantile μ p) = p := by
  set S := {v : ℝ | p ≤ cdf μ v} with hS
  have hne : S.Nonempty := by
    obtain ⟨v, hv⟩ := ((tendsto_cdf_atTop μ).eventually (lt_mem_nhds hp1)).exists
    exact ⟨v, hv.le⟩
  have hbdd : BddBelow S := by
    obtain ⟨v0, hv0⟩ :=
      Filter.eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually (gt_mem_nhds hp0))
    refine ⟨v0, fun v hv => ?_⟩
    by_contra h
    push Not at h
    have := hv0 v h.le
    simp only [hS, mem_ofPred_eq] at hv
    linarith
  have hclosed : IsClosed S := isClosed_le continuous_const hcont
  have hmem : ResAllocGaps.quantile μ p ∈ S := hclosed.csInf_mem hne hbdd
  apply le_antisymm _ hmem
  by_contra h
  push Not at h
  set q := ResAllocGaps.quantile μ p
  have hev : ∀ᶠ v in nhdsWithin q (Iio q), p < cdf μ v :=
    ((hcont.continuousAt (x := q)).tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds h)
  obtain ⟨v, hv1, hv2⟩ := (hev.and self_mem_nhdsWithin).exists
  have : q ≤ v := csInf_le hbdd hv1.le
  exact absurd hv2 (not_lt.mpr this)

private lemma ceVal_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0) :
    ∀ n k : ℕ, 0 ≤ ceVal μ n k := by
  have hae : ∀ᵐ x ∂μ, (0 : ℝ) ≤ x := by
    rw [ae_iff]
    have : {a : ℝ | ¬ (0 : ℝ) ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact hμ
  intro n
  induction n with
  | zero => intro k; simp [ceVal]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [ceVal]
    | succ j =>
      rw [ceVal]
      split_ifs
      · have h1 := integral_nonneg_of_ae (ae_restrict_of_ae hae
          (s := Ici (ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)))))
        have h2 := ih j
        have h3 := ih (j + 1)
        have h4 := measureReal_nonneg (μ := μ)
          (s := Ici (ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))))
        have h5 := measureReal_nonneg (μ := μ)
          (s := Iio (ResAllocGaps.quantile μ (1 - ((j + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ))))
        have := mul_nonneg h2 h4
        have := mul_nonneg h3 h5
        linarith
      · have h1 := integral_nonneg_of_ae hae
        have h2 := ih j
        linarith

private lemma ceVal_zero (μ : Measure ℝ) (n : ℕ) : ceVal μ n 0 = 0 := by
  cases n <;> simp [ceVal]

private lemma wSeq_succ (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (k : ℕ) :
    wSeq γ (k + 1) = ((k : ℝ) + 1) / (((k : ℝ) + 1) + γ) * wSeq γ k +
      1 / (((k : ℝ) + 1) + γ) * (((k : ℝ) + 1) ^ (1 - γ) / (1 - γ)) := by
  cases k with
  | zero =>
    simp only [wSeq, if_true, Nat.cast_zero, zero_add, Real.one_rpow, mul_zero]
    have h1 : 0 < 1 - γ := by linarith
    have h2 : 0 < 1 + γ := by linarith
    have h3 : (1 - γ ^ 2) = (1 - γ) * (1 + γ) := by ring
    rw [h3]; field_simp
  | succ m =>
    rw [wSeq, if_neg (Nat.succ_ne_zero m)]

/-- A positive sequence obeying `x_n = c_n x_{n-1} + d_n` with `n(1-c_n) → a > 0`,
`c_n ≥ 0` and `n d_n → b` is bounded. -/
private lemma bdd_of_rec (x c d : ℕ → ℝ) (a b : ℝ) (ha : 0 < a) (hx0 : ∀ n, 0 ≤ x n)
    (hrec : ∀ᶠ n in atTop, x n = c n * x (n - 1) + d n ∧ 0 ≤ c n)
    (hc : Tendsto (fun n : ℕ => (n : ℝ) * (1 - c n)) atTop (nhds a))
    (hd : Tendsto (fun n : ℕ => (n : ℝ) * d n) atTop (nhds b)) :
    ∃ C : ℝ, ∀ n : ℕ, |x n| ≤ C := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hrec.and ((hc.eventually (lt_mem_nhds (half_lt_self ha))).and
    ((hd.eventually (gt_mem_nhds (lt_add_one b))).and (eventually_ge_atTop 1))))
  set B := max (b + 1) 0 with hB
  set M := max (x N) (2 * B / a) with hM
  have hB0 : 0 ≤ B := le_max_right _ _
  have hM0 : 0 ≤ M := le_trans (hx0 N) (le_max_left _ _)
  have hMB : B ≤ a / 2 * M := by
    have : 2 * B / a ≤ M := le_max_right _ _
    rw [div_le_iff₀ ha] at this; linarith
  have hclaim : ∀ m : ℕ, x (N + m) ≤ M := by
    intro m
    induction m with
    | zero => simp [hM]
    | succ m ih =>
      obtain ⟨⟨hr, hc0⟩, hca, hdb, hn1⟩ := hN (N + (m + 1)) (by omega)
      have hsub : N + (m + 1) - 1 = N + m := by omega
      rw [hsub] at hr
      set n := N + (m + 1) with hn
      have hnpos : (0 : ℝ) < n := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith
      have h1 : (n : ℝ) * c n ≤ n - a / 2 := by nlinarith
      have h2 : (n : ℝ) * c n * x (N + m) ≤ (n * c n) * M :=
        mul_le_mul_of_nonneg_left ih (mul_nonneg hnpos.le hc0)
      have h3 : (n * c n) * M ≤ (n - a / 2) * M := mul_le_mul_of_nonneg_right h1 hM0
      have h4 : (n : ℝ) * d n ≤ B := le_trans hdb.le (le_max_left _ _)
      have h5 : (n : ℝ) * x n ≤ n * M := by
        rw [hr]; nlinarith
      exact le_of_mul_le_mul_left h5 hnpos
  refine ⟨M + ∑ i ∈ Finset.range N, x i, fun n => ?_⟩
  rw [abs_of_nonneg (hx0 n)]
  have hS0 : 0 ≤ ∑ i ∈ Finset.range N, x i := Finset.sum_nonneg (fun i _ => hx0 i)
  rcases lt_or_ge n N with h | h
  · have := Finset.single_le_sum (fun i _ => hx0 i) (Finset.mem_range.mpr h)
    linarith
  · have := hclaim (n - N)
    rw [Nat.add_sub_cancel' h] at this
    linarith

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Iio 0) = 0)
    (hcont : Continuous (fun x : ℝ => cdf μ x))
    (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) (hD : BalkemaDeHaan.ExpDomain.InD μ (evdCDF γ))
    (k : ℕ) (hk : 1 ≤ k) :
    (fun n : ℕ => ceVal μ n k - wSeq γ k * U μ n) =o[atTop] (fun n : ℕ => U μ n) := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  have hmean := frechet_mean_finite μ hμ γ ⟨hγ0, hγ1⟩ hD
  obtain ⟨V, hVpos, hVU, hVs⟩ := frechet_smooth_normalization μ γ ⟨hγ0, hγ1⟩ hD
  obtain ⟨hint, hRpos, hK, -⟩ := frechet_tail_integral μ γ ⟨hγ0, hγ1⟩ hD
  obtain ⟨hUinf, hUrv⟩ := frechet_quantile_regVar μ γ hγ0 hD
  set c0 := γ / (1 - γ) with hc0def
  have h1γ : 0 < 1 - γ := by linarith
  have hUn : Tendsto (fun n : ℕ => U μ n) atTop atTop := hUinf.comp tendsto_natCast_atTop_atTop
  have hUpos : ∀ᶠ n : ℕ in atTop, 0 < U μ n := hUn.eventually (eventually_gt_atTop 0)
  have hr : Tendsto (fun n : ℕ => V (n - 1) / V n) atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub (hVs.mul tendsto_one_div_atTop_nhds_zero_nat)
    rw [mul_zero, sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have : (n : ℝ) ≠ 0 := by linarith
    field_simp; ring
  have hmain : ∀ j : ℕ, Tendsto (fun n : ℕ => ceVal μ n j / V n) atTop (nhds (wSeq γ j)) := by
    intro j
    induction j with
    | zero =>
      simp only [ceVal_zero, zero_div]
      simp [wSeq]
    | succ k ih =>
      set kr : ℝ := (k : ℝ) + 1 with hkr
      have hkr0 : 0 < kr := by positivity
      set x : ℕ → ℝ := fun n => ceVal μ n (k + 1) / V n with hxdef
      set q : ℕ → ℝ := fun n => ResAllocGaps.quantile μ (1 - kr / n) with hqdef
      have hqU : ∀ n : ℕ, q n = U μ ((1 / kr) * n) := by
        intro n
        simp only [hqdef, U]
        congr 2
        rw [div_mul_eq_mul_div, one_mul, one_div_div]
      have hqV : Tendsto (fun n : ℕ => q n / V n) atTop (nhds (kr ^ (-γ))) := by
        have h1 : Tendsto (fun n : ℕ => U μ ((1 / kr) * n) / U μ n) atTop
            (nhds ((1 / kr) ^ γ)) := (hUrv (1 / kr) (by positivity)).comp tendsto_natCast_atTop_atTop
        have h2 := h1.div hVU one_ne_zero
        rw [div_one, one_div, Real.inv_rpow hkr0.le, ← Real.rpow_neg hkr0.le] at h2
        refine h2.congr' ?_
        filter_upwards [hUpos] with n hn
        rw [hqU n]
        have := hVpos n
        simp only [Pi.div_apply]
        rw [div_mul_eq_mul_div, one_mul]
        field_simp
      have hqinf : Tendsto q atTop atTop := by
        have := hUinf.comp (tendsto_natCast_atTop_atTop.const_mul_atTop
          (show (0 : ℝ) < 1 / kr by positivity))
        refine this.congr' (Eventually.of_forall fun n => ?_)
        simp only [Function.comp]; rw [hqU n]
      have hFq : ∀ n : ℕ, k + 1 < n → tailF μ (q n) = kr / n := by
        intro n hn
        have hn' : kr < n := by rw [hkr]; exact_mod_cast hn
        have hnpos : (0 : ℝ) < n := by linarith
        have hp0 : 0 < 1 - kr / n := by rw [sub_pos, div_lt_one hnpos]; exact hn'
        have hkn : 0 < kr / n := by positivity
        have hp1 : 1 - kr / n < 1 := by linarith
        simp only [tailF, hqdef]
        rw [cdf_quantile' μ hcont _ hp0 hp1]; ring
      -- n R(q_n) / V(n) → c0 kr kr^{-γ}
      have hRq : Tendsto (fun n : ℕ => (n : ℝ) * (∫ u in Ioi (q n), tailF μ u) / V n) atTop
          (nhds (kr * (c0 * kr ^ (-γ)))) := by
        have := tendsto_const_nhds (x := kr) |>.mul ((hK.comp hqinf).mul hqV)
        refine this.congr' ?_
        filter_upwards [eventually_gt_atTop (k + 1), hqinf.eventually (eventually_gt_atTop 0)]
          with n hn hqpos
        simp only [Function.comp]
        rw [hFq n hn]
        have hnpos : (0 : ℝ) < n := by
          have : ((k + 1 : ℕ) : ℝ) < n := by exact_mod_cast hn
          have : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
          linarith
        have := hVpos n
        field_simp
      set c : ℕ → ℝ := fun n => (1 - kr / n) * (V (n - 1) / V n) with hcdef
      set d : ℕ → ℝ := fun n => kr / n * (V (n - 1) / V n) * (ceVal μ (n - 1) k / V (n - 1)) +
        (∫ u in Ioi (q n), tailF μ u) / V n + q n * (kr / n) / V n with hddef
      have hrecx : ∀ n : ℕ, k + 1 < n → x n = c n * x (n - 1) + d n := by
        intro n hn
        have h66 := lemma_6_6 μ hμ hcont hmean n (k + 1) (by omega) (by omega) hn.le
        simp only [if_pos hn, Nat.add_sub_cancel] at h66
        push_cast at h66
        rw [← hkr] at h66
        have hV1 := hVpos (n - 1)
        have hV0 := hVpos n
        simp only [hxdef, hcdef, hddef, hqdef]
        rw [h66]
        field_simp
        ring
      have hc : Tendsto (fun n : ℕ => (n : ℝ) * (1 - c n)) atTop (nhds (kr + γ)) := by
        have := hVs.add ((tendsto_const_nhds (x := kr)).mul hr)
        rw [mul_one, add_comm] at this
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have : (n : ℝ) ≠ 0 := by linarith
        simp only [hcdef]
        field_simp
        ring
      set b := kr * 1 * wSeq γ k + kr * (c0 * kr ^ (-γ)) + kr * kr ^ (-γ) with hbdef
      have hd : Tendsto (fun n : ℕ => (n : ℝ) * d n) atTop (nhds b) := by
        have hy : Tendsto (fun n : ℕ => ceVal μ (n - 1) k / V (n - 1)) atTop (nhds (wSeq γ k)) :=
          ih.comp (tendsto_sub_atTop_nat 1)
        have := ((((tendsto_const_nhds (x := kr)).mul hr).mul hy).add hRq).add
          ((tendsto_const_nhds (x := kr)).mul hqV)
        refine this.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have : (n : ℝ) ≠ 0 := by linarith
        have := hVpos n
        simp only [hddef]
        field_simp
      have ha : 0 < kr + γ := by linarith
      have hx0 : ∀ n, 0 ≤ x n := fun n => div_nonneg (ceVal_nonneg μ hμ n (k + 1)) (hVpos n).le
      obtain ⟨C, hC⟩ := bdd_of_rec x c d (kr + γ) b ha hx0
        (by
          filter_upwards [eventually_gt_atTop (k + 1)] with n hn
          refine ⟨hrecx n hn, ?_⟩
          have hn' : kr < n := by rw [hkr]; exact_mod_cast hn
          have hnpos : (0 : ℝ) < n := by linarith
          have : 0 ≤ 1 - kr / n := by rw [sub_nonneg, div_le_one hnpos]; exact hn'.le
          exact mul_nonneg this (div_nonneg (hVpos _).le (hVpos _).le)) hc hd
      have hrecC : Tendsto (fun n : ℕ => (n : ℝ) * (x n - x (n - 1)) + (kr + γ) * x (n - 1) - b)
          atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => (kr + γ) - (n : ℝ) * (1 - c n)) atTop (nhds 0) := by
          have := (tendsto_const_nhds (x := kr + γ)).sub hc
          rwa [sub_self] at this
        have hbd : IsBoundedUnder (· ≤ ·) atTop ((‖·‖) ∘ fun n : ℕ => x (n - 1)) :=
          isBoundedUnder_of ⟨C, fun n => by
            simp only [Function.comp, Real.norm_eq_abs]; exact hC (n - 1)⟩
        have h2 := (h1.zero_mul_isBoundedUnder_le hbd).add
          (show Tendsto (fun n : ℕ => (n : ℝ) * d n - b) atTop (nhds 0) by
            have := hd.sub (tendsto_const_nhds (x := b)); rwa [sub_self] at this)
        rw [add_zero] at h2
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop (k + 1)] with n hn
        rw [hrecx n hn]
        ring
      have hlim := lemma_C_3 (kr + γ) b ha x ⟨C, hC⟩ hrecC
      have hw := wSeq_succ γ hγ0 hγ1 k
      rw [← hkr] at hw
      have hbw : b / (kr + γ) = wSeq γ (k + 1) := by
        rw [hw, hbdef]
        have hp : kr ^ (1 - γ) = kr * kr ^ (-γ) := by
          rw [show (1 : ℝ) - γ = 1 + -γ by ring, Real.rpow_add hkr0, Real.rpow_one]
        rw [hp, hc0def]
        field_simp
        ring
      rw [hbw] at hlim
      exact hlim
  have h1 : Tendsto (fun n : ℕ => ceVal μ n k / U μ n) atTop (nhds (wSeq γ k)) := by
    have := (hmain k).mul hVU
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [hUpos] with n hn
    have := hVpos n
    field_simp
  rw [isLittleO_iff_tendsto']
  · have := h1.sub (tendsto_const_nhds (x := wSeq γ k))
    rw [sub_self] at this
    refine this.congr' ?_
    filter_upwards [hUpos] with n hn
    field_simp
  · filter_upwards [hUpos] with n hn h0
    exact absurd h0 hn.ne'
