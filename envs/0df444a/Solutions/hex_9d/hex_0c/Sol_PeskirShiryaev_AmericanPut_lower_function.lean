-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.lower_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:05:25.556927+00:00
-- url     : https://prove2.me/submissions/523464dd-7dc6-49aa-9f6c-3523099d2849

import Definitions.hex_93.hex_ab.Def_PeskirShiryaev_AmericanPut_Premium
open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut
open scoped NNReal ENNReal

lemma lower_function_pdf_le (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v x ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  rw [gaussianPDFReal_def]
  have h1 : Real.exp (-(x - 0) ^ 2 / (2 * v)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    apply div_nonpos_of_nonpos_of_nonneg
    · nlinarith [sq_nonneg (x - 0)]
    · positivity
  have h2 : 0 ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by positivity
  exact mul_le_of_le_one_right h2 h1

lemma lower_function_Icc_le (v : ℝ≥0) (hv : v ≠ 0) (k : ℝ) (hk : 0 ≤ k) :
    gaussianReal 0 v (Set.Icc (-k) k) ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ * (2 * k)) := by
  rw [gaussianReal_apply _ hv]
  calc ∫⁻ x in Set.Icc (-k) k, gaussianPDF 0 v x
      ≤ ∫⁻ x in Set.Icc (-k) k, ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) := by
        apply lintegral_mono
        intro x
        exact ENNReal.ofReal_le_ofReal (lower_function_pdf_le v x)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹) * volume (Set.Icc (-k) k) :=
        setLIntegral_const _ _
    _ = _ := by
        rw [Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

lemma lower_function_tail (v : ℝ≥0) (hv : 0 < (v : ℝ)) (k : ℝ) (hk : 0 ≤ k)
    (hkv : 2 * k ^ 2 ≤ v) :
    gaussianReal 0 v (Set.Ici (-k)) ≤ ENNReal.ofReal (4/5) := by
  have hv0 : v ≠ 0 := by intro h; simp [h] at hv
  have hc : (Real.sqrt (2 * Real.pi * v))⁻¹ * (2 * k) ≤ 3/5 := by
    have hs : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
    rw [inv_mul_le_iff₀ hs]
    have hsq : Real.sqrt (2 * Real.pi * v) ^ 2 = 2 * Real.pi * v := Real.sq_sqrt (by positivity)
    have hpi := Real.pi_gt_three
    have hpv : 3 * (v : ℝ) ≤ Real.pi * v := by nlinarith
    nlinarith [hsq, hs.le, mul_nonneg hk hs.le]
  have hIcc : (gaussianReal 0 v).real (Set.Icc (-k) k) ≤ 3/5 := by
    have := lower_function_Icc_le v hv0 k hk
    rw [measureReal_def]
    calc ((gaussianReal 0 v) (Set.Icc (-k) k)).toReal
        ≤ (ENNReal.ofReal ((Real.sqrt (2 * Real.pi * v))⁻¹ * (2 * k))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top this
      _ = _ := ENNReal.toReal_ofReal (by positivity)
      _ ≤ 3/5 := hc
  have hsym : (gaussianReal 0 v).real (Set.Ioi k) = (gaussianReal 0 v).real (Set.Iio (-k)) := by
    have h := gaussianReal_map_neg (μ := (0:ℝ)) (v := v)
    rw [neg_zero] at h
    have h2 : ((gaussianReal 0 v).map (fun x => -x)).real (Set.Iio (-k)) =
        (gaussianReal 0 v).real ((fun x : ℝ => -x) ⁻¹' Set.Iio (-k)) :=
      map_measureReal_apply measurable_neg measurableSet_Iio
    have h3 : (fun x : ℝ => -x) ⁻¹' Set.Iio (-k) = Set.Ioi k := by ext x; simp
    rw [h, h3] at h2
    exact h2.symm
  have hcomp : (gaussianReal 0 v).real (Set.Iio (-k)) + (gaussianReal 0 v).real (Set.Ici (-k)) = 1 := by
    have := measureReal_add_measureReal_compl (μ := gaussianReal 0 v) (measurableSet_Iio (a := -k))
    rw [Set.compl_Iio, probReal_univ] at this
    exact this
  have hun : (gaussianReal 0 v).real (Set.Ici (-k)) ≤
      (gaussianReal 0 v).real (Set.Icc (-k) k) + (gaussianReal 0 v).real (Set.Ioi k) := by
    rw [← Set.Icc_union_Ioi_eq_Ici (by linarith : -k ≤ k)]
    exact measureReal_union_le _ _
  have hb : (gaussianReal 0 v).real (Set.Ici (-k)) ≤ 4/5 := by linarith
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hb

lemma lower_function_cheb (w : ℝ≥0) (c : ℝ) (hc : 0 < c) :
    gaussianReal 0 w {x | c ≤ |x|} ≤ ENNReal.ofReal (w / c ^ 2) := by
  have := meas_ge_le_variance_div_sq (μ := gaussianReal 0 w)
    (memLp_id_gaussianReal' 2 (by simp)) hc
  simpa [integral_id_gaussianReal, variance_id_gaussianReal] using this

lemma lower_function_main {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (T0 : ℝ≥0) (hT0 : 0 < T0)
    (hT0s : Real.sqrt T0 * |M.r - M.sigma ^ 2 / 2| ≤ M.sigma / 4) (N : ℕ) (ρ : ℝ) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1/2) :
    M.P {ω | ∀ u : ℝ≥0, u ≤ T0 → 1 ≤ M.stock 1 u ω} ≤
      ENNReal.ofReal ((4/5) ^ N) + N * ENNReal.ofReal (16 * ρ) := by
  have := M.probability
  set γ := M.r - M.sigma ^ 2 / 2 with hγ
  have hσ := M.sigma_pos
  have hT0r : (0:ℝ) < T0 := hT0
  let a : ℕ → ℝ≥0 := fun i => T0 * (Real.toNNReal ρ) ^ (N - i)
  have ha_r : ∀ i, (a i : ℝ) = T0 * ρ ^ (N - i) := by
    intro i; simp [a, Real.coe_toNNReal _ hρ0.le]
  have ha_mono : Monotone a := by
    intro i j hij
    rw [← NNReal.coe_le_coe, ha_r, ha_r]
    apply mul_le_mul_of_nonneg_left _ T0.2
    exact pow_le_pow_of_le_one hρ0.le (by linarith) (Nat.sub_le_sub_left hij N)
  let k : ℕ → ℝ := fun i => Real.sqrt (a (i + 1)) / 2
  let D : ℕ → Ω → ℝ := fun i ω => M.B (a (i + 1)) ω - M.B (a i) ω
  let W : ℕ → Set Ω := fun i => {ω | Real.sqrt (a (i + 1)) / 4 ≤ |M.B (a i) ω|}
  -- basic facts about the times
  have hA_pos : ∀ i, (0:ℝ) < a (i + 1) := by
    intro i; rw [ha_r]; positivity
  have hA_le : ∀ i, (a (i + 1) : ℝ) ≤ T0 := by
    intro i; rw [ha_r]
    exact mul_le_of_le_one_right T0.2 (pow_le_one₀ hρ0.le (by linarith))
  have hai : ∀ i, i < N → (a i : ℝ) = ρ * a (i + 1) := by
    intro i hi
    rw [ha_r, ha_r, show N - i = (N - (i + 1)) + 1 by omega, pow_succ]
    ring
  -- containment
  have hsub : {ω | ∀ u : ℝ≥0, u ≤ T0 → 1 ≤ M.stock 1 u ω} ⊆
      (⋂ i ∈ Finset.range N, (D i) ⁻¹' Set.Ici (-k i)) ∪ (⋃ i ∈ Finset.range N, W i) := by
    intro ω hω
    by_cases hall : ∀ i ∈ Finset.range N, -k i ≤ D i ω
    · left
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Ici]
      exact hall
    · right
      push Not at hall
      obtain ⟨i, hi, hlt⟩ := hall
      simp only [Set.mem_iUnion]
      refine ⟨i, hi, ?_⟩
      have hiN : i < N := Finset.mem_range.1 hi
      have hle : a (i + 1) ≤ T0 := NNReal.coe_le_coe.1 (hA_le i)
      have hS := hω (a (i + 1)) hle
      simp only [Model.stock, one_mul, Real.one_le_exp_iff] at hS
      set A : ℝ := ((a (i + 1) : ℝ≥0) : ℝ) with hA
      set s : ℝ := Real.sqrt A with hs
      have hs0 : 0 < s := Real.sqrt_pos.2 (hA_pos i)
      have hss : s * s = A := Real.mul_self_sqrt (hA_pos i).le
      have hsT : s ≤ Real.sqrt T0 := Real.sqrt_le_sqrt (hA_le i)
      have hγs : |γ| * s ≤ M.sigma / 4 :=
        calc |γ| * s ≤ |γ| * Real.sqrt T0 := mul_le_mul_of_nonneg_left hsT (abs_nonneg _)
          _ = Real.sqrt T0 * |γ| := mul_comm _ _
          _ ≤ M.sigma / 4 := hT0s
      have hγA : |γ| * A ≤ M.sigma / 4 * s := by
        rw [← hss, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hγs hs0.le
      have hγA' : γ * A ≤ |γ| * A :=
        mul_le_mul_of_nonneg_right (le_abs_self γ) (hA_pos i).le
      have hDlt : D i ω < -(s / 2) := hlt
      have hDσ : M.sigma * D i ω < M.sigma * (-(s / 2)) := mul_lt_mul_of_pos_left hDlt hσ
      have hDexp : M.sigma * D i ω = M.sigma * M.B (a (i + 1)) ω - M.sigma * M.B (a i) ω := by
        simp only [D]; ring
      have hS' : 0 ≤ M.sigma * M.B (a (i + 1)) ω + γ * A := hS
      have h1 : M.sigma * (s / 4) < M.sigma * M.B (a i) ω := by
        linarith
      have h2 : s / 4 < M.B (a i) ω := lt_of_mul_lt_mul_left h1 hσ.le
      show s / 4 ≤ |M.B (a i) ω|
      exact h2.le.trans (le_abs_self _)
  -- independence product
  have hInd : iIndepFun D M.P :=
    (M.brownian.toIsPreBrownianReal.hasIndepIncrements).nat ha_mono
  have hprod := hInd.measure_inter_preimage_eq_mul (Finset.range N)
    (sets := fun i => Set.Ici (-k i)) (fun i _ => measurableSet_Ici)
  have hFi : ∀ i ∈ Finset.range N, M.P (D i ⁻¹' Set.Ici (-k i)) ≤ ENNReal.ofReal (4/5) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.1 hi
    have hlaw := M.brownian.toIsPreBrownianReal.hasLaw_sub (a (i + 1)) (a i)
    have hv : ((nndist (a (i + 1)).1 (a i).1 : ℝ≥0) : ℝ) = (a (i + 1) : ℝ) - ρ * a (i + 1) := by
      rw [coe_nndist, Real.dist_eq]
      simp only [NNReal.val_eq_coe]
      rw [hai i hiN, abs_of_nonneg]
      nlinarith [hA_pos i]
    have heq : M.P (D i ⁻¹' Set.Ici (-k i)) =
        gaussianReal 0 (nndist (a (i + 1)).1 (a i).1) {x | -k i ≤ x} :=
      hlaw.measure_eq (p := fun x => -k i ≤ x) measurableSet_Ici
    rw [heq]
    apply lower_function_tail
    · rw [hv]; nlinarith [hA_pos i]
    · simp only [k]; positivity
    · rw [hv]
      simp only [k]
      rw [div_pow, Real.sq_sqrt (hA_pos i).le]
      nlinarith [hA_pos i]
  have hWi : ∀ i ∈ Finset.range N, M.P (W i) ≤ ENNReal.ofReal (16 * ρ) := by
    intro i hi
    have hiN : i < N := Finset.mem_range.1 hi
    have hlaw := M.brownian.toIsPreBrownianReal.hasLaw_eval (a i)
    have hc : 0 < Real.sqrt (a (i + 1)) / 4 := by
      have := Real.sqrt_pos.2 (hA_pos i); positivity
    have heq : M.P (W i) = gaussianReal 0 (a i) {x | Real.sqrt (a (i + 1)) / 4 ≤ |x|} :=
      hlaw.measure_eq (p := fun x => Real.sqrt (a (i + 1)) / 4 ≤ |x|)
        (measurableSet_le measurable_const continuous_abs.measurable)
    rw [heq]
    refine (lower_function_cheb (a i) _ hc).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    have hne := (hA_pos i).ne'
    rw [div_pow, Real.sq_sqrt (hA_pos i).le, hai i hiN]
    field_simp
    ring
  calc M.P {ω | ∀ u : ℝ≥0, u ≤ T0 → 1 ≤ M.stock 1 u ω}
      ≤ M.P ((⋂ i ∈ Finset.range N, (D i) ⁻¹' Set.Ici (-k i)) ∪ (⋃ i ∈ Finset.range N, W i)) :=
        measure_mono hsub
    _ ≤ M.P (⋂ i ∈ Finset.range N, (D i) ⁻¹' Set.Ici (-k i)) + M.P (⋃ i ∈ Finset.range N, W i) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal ((4/5) ^ N) + N * ENNReal.ofReal (16 * ρ) := by
        gcongr
        · rw [hprod]
          calc ∏ i ∈ Finset.range N, M.P (D i ⁻¹' Set.Ici (-k i))
              ≤ ∏ i ∈ Finset.range N, ENNReal.ofReal (4/5) := Finset.prod_le_prod' hFi
            _ = ENNReal.ofReal ((4/5) ^ N) := by
              rw [Finset.prod_const, Finset.card_range, ENNReal.ofReal_pow (by norm_num)]
        · calc M.P (⋃ i ∈ Finset.range N, W i) ≤ ∑ i ∈ Finset.range N, M.P (W i) :=
                measure_biUnion_finset_le _ _
            _ ≤ ∑ i ∈ Finset.range N, ENNReal.ofReal (16 * ρ) := Finset.sum_le_sum hWi
            _ = N * ENNReal.ofReal (16 * ρ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω) (h : ℝ≥0) (hh : 0 < h) :
    M.P {ω | ∀ u : ℝ≥0, u ≤ h → 1 ≤ M.stock 1 u ω} = 0 := by
  set γ := M.r - M.sigma ^ 2 / 2 with hγ
  have hσ := M.sigma_pos
  set c : ℝ := M.sigma / (4 * (|γ| + 1)) with hc
  have hcpos : 0 < c := by positivity
  set T0 : ℝ≥0 := min h (Real.toNNReal (c ^ 2)) with hT0
  have hT0pos : 0 < T0 := lt_min hh (Real.toNNReal_pos.2 (pow_pos hcpos 2))
  have hT0le : T0 ≤ h := min_le_left _ _
  have hT0c : (T0 : ℝ) ≤ c ^ 2 := by
    have h1 : T0 ≤ Real.toNNReal (c ^ 2) := min_le_right _ _
    have h2 := NNReal.coe_le_coe.2 h1
    rwa [Real.coe_toNNReal _ (sq_nonneg c)] at h2
  have hsqrt : Real.sqrt T0 * |γ| ≤ M.sigma / 4 := by
    have h1 : Real.sqrt T0 ≤ c :=
      calc Real.sqrt T0 ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hT0c
        _ = c := Real.sqrt_sq hcpos.le
    calc Real.sqrt T0 * |γ| ≤ c * |γ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ M.sigma / 4 := by
        rw [hc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg γ]
  have hsub : {ω | ∀ u : ℝ≥0, u ≤ h → 1 ≤ M.stock 1 u ω} ⊆
      {ω | ∀ u : ℝ≥0, u ≤ T0 → 1 ≤ M.stock 1 u ω} :=
    fun ω hω u hu => hω u (hu.trans hT0le)
  refine le_antisymm ?_ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  rw [zero_add]
  have hεr : (0:ℝ) < ε := hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by linarith : (0:ℝ) < ε / 2)
    (by norm_num : (4/5:ℝ) < 1)
  have hN1 : (0:ℝ) < N + 1 := by positivity
  set ρ : ℝ := min (1/2) (ε / (32 * (N + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1/2 := min_le_left _ _
  have hρ2 : ρ ≤ ε / (32 * (N + 1)) := min_le_right _ _
  have hmain := lower_function_main M T0 hT0pos hsqrt N ρ hρ0 hρ1
  have hNρ : (N:ℝ) * (16 * ρ) ≤ ε / 2 := by
    calc (N:ℝ) * (16 * ρ) ≤ N * (16 * (ε / (32 * (N + 1)))) := by gcongr
      _ = ε / 2 * (N / (N + 1)) := by field_simp; ring
      _ ≤ ε / 2 * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one hN1]; linarith
      _ = ε / 2 := mul_one _
  calc M.P {ω | ∀ u : ℝ≥0, u ≤ h → 1 ≤ M.stock 1 u ω}
      ≤ M.P {ω | ∀ u : ℝ≥0, u ≤ T0 → 1 ≤ M.stock 1 u ω} := measure_mono hsub
    _ ≤ ENNReal.ofReal ((4/5) ^ N) + N * ENNReal.ofReal (16 * ρ) := hmain
    _ = ENNReal.ofReal ((4/5) ^ N + N * (16 * ρ)) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        linarith
    _ = ε := ENNReal.ofReal_coe_nnreal
