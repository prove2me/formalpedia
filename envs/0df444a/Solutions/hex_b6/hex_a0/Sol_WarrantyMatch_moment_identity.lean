-- Prove2me | solution 1 for WarrantyMatch.moment_identity
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-04T22:19:39.574651+00:00
-- url     : https://prove2.me/submissions/1fb62ea0-1e8f-4406-b8e2-3bd3aa123a12

import Mathlib
import Definitions.hex_60.hex_bf.Def_WarrantyMatch_Model

open MeasureTheory ProbabilityTheory Filter Topology Finset WarrantyMatch

private lemma tendsto_nat_pow_mul_const_pow_zero {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (p : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ p * r ^ n) atTop (nhds 0) := by
  by_cases hr : r = 0
  · subst hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hne : n ≠ 0 := by omega
    simp [zero_pow hne]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    -- Use a = r⁻¹ - 1 > 0 and (1 + a)^n ≥ C(n, p+1) a^(p+1), or simply exp(-c*n)
    have hlog : 0 < -Real.log r := by
      have : Real.log r < 0 := Real.log_neg hrpos hr1
      linarith
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero p
    have h2 : Tendsto (fun n : ℕ => (-Real.log r) * (n : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hlog tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun n : ℕ => ((-Real.log r) * (n : ℝ)) ^ p *
        Real.exp (-((-Real.log r) * (n : ℝ)))) atTop (nhds 0) :=
      h1.comp h2
    have h4 : Tendsto (fun n : ℕ => ((-Real.log r) ^ p)⁻¹ *
        (((-Real.log r) * (n : ℝ)) ^ p * Real.exp (-((-Real.log r) * (n : ℝ)))))
        atTop (nhds (((-Real.log r) ^ p)⁻¹ * 0)) :=
      h3.const_mul _
    rw [mul_zero] at h4
    refine h4.congr fun n => ?_
    rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero p hlog.ne'), one_mul]
    congr 1
    rw [neg_mul, neg_neg, mul_comm, Real.exp_nat_mul, Real.exp_log hrpos]

private lemma hasSum_succ_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) * r ^ k) (1 / (1 - r) ^ 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have h1r : 1 - r ≠ 0 := by linarith
  have h1r2 : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 h1r
  have hpart : ∀ N : ℕ,
      (1 - r) ^ 2 * ∑ k ∈ range N, ((k : ℝ) + 1) * r ^ k =
        1 - ((N : ℝ) + 1) * r ^ N + (N : ℝ) * r ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hlim_rhs : Tendsto (fun N : ℕ => 1 - ((N : ℝ) + 1) * r ^ N + (N : ℝ) * r ^ (N + 1))
      atTop (nhds 1) := by
    have h0 : Tendsto (fun N : ℕ => r ^ N) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) atTop (nhds 0) := by
      simpa using tendsto_nat_pow_mul_const_pow_zero hr0 hr1 1
    have h2 : Tendsto (fun N : ℕ => (N : ℝ) * r ^ (N + 1)) atTop (nhds 0) := by
      have := h1.mul_const r
      rw [zero_mul] at this
      exact this.congr fun N => by rw [pow_succ]; ring
    have hcomb : Tendsto (fun N : ℕ => 1 - ((N : ℝ) * r ^ N + r ^ N) + (N : ℝ) * r ^ (N + 1))
        atTop (nhds (1 - (0 + 0) + 0)) :=
      ((tendsto_const_nhds.sub (h1.add h0)).add h2)
    simpa [add_mul, one_mul] using hcomb
  have hlim := hlim_rhs.const_mul ((1 - r) ^ 2)⁻¹
  simp only [mul_one, one_div] at hlim ⊢
  refine hlim.congr fun N => ?_
  rw [← hpart N, ← mul_assoc, inv_mul_cancel₀ h1r2, one_mul]

private lemma hasSum_succ_sq_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun k : ℕ => ((k : ℝ) + 1) ^ 2 * r ^ k) ((1 + r) / (1 - r) ^ 3) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have h1r : 1 - r ≠ 0 := by linarith
  have h1r3 : (1 - r) ^ 3 ≠ 0 := pow_ne_zero 3 h1r
  have hpart : ∀ N : ℕ,
      (1 - r) ^ 3 * ∑ k ∈ range N, ((k : ℝ) + 1) ^ 2 * r ^ k =
        (1 + r) - ((N : ℝ) + 1) ^ 2 * r ^ N +
          (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * r ^ (N + 1) -
          (N : ℝ) ^ 2 * r ^ (N + 2) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add, ih]
      push_cast
      ring
  have h0 : Tendsto (fun N : ℕ => r ^ N) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) * r ^ N) atTop (nhds 0) := by
    simpa using tendsto_nat_pow_mul_const_pow_zero hr0 hr1 1
  have h2 : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * r ^ N) atTop (nhds 0) :=
    tendsto_nat_pow_mul_const_pow_zero hr0 hr1 2
  have hlim_rhs : Tendsto (fun N : ℕ =>
      (1 + r) - ((N : ℝ) + 1) ^ 2 * r ^ N +
        (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * r ^ (N + 1) -
        (N : ℝ) ^ 2 * r ^ (N + 2)) atTop (nhds (1 + r)) := by
    have ha : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ 2 * r ^ N) atTop (nhds 0) := by
      have := (h2.add (h1.const_mul 2)).add h0
      simp only [mul_zero, add_zero] at this
      exact this.congr fun N => by ring
    have hb : Tendsto (fun N : ℕ => (2 * (N : ℝ) ^ 2 + 2 * (N : ℝ) - 1) * r ^ (N + 1))
        atTop (nhds 0) := by
      have := (((h2.const_mul 2).add (h1.const_mul 2)).sub h0).mul_const r
      simp only [mul_zero, add_zero, sub_zero, zero_mul] at this
      exact this.congr fun N => by rw [pow_succ]; ring
    have hc : Tendsto (fun N : ℕ => (N : ℝ) ^ 2 * r ^ (N + 2)) atTop (nhds 0) := by
      have := h2.mul_const (r ^ 2)
      rw [zero_mul] at this
      exact this.congr fun N => by rw [pow_add]; ring
    have hcomb := ((tendsto_const_nhds (x := 1 + r)).sub ha).add hb |>.sub hc
    simpa using hcomb
  have hlim := hlim_rhs.const_mul ((1 - r) ^ 3)⁻¹
  rw [show ((1 - r) ^ 3)⁻¹ * (1 + r) = (1 + r) / (1 - r) ^ 3 by ring] at hlim
  refine hlim.congr fun N => ?_
  rw [← hpart N, ← mul_assoc, inv_mul_cancel₀ h1r3, one_mul]

private lemma ennreal_tsum_zero_add (f : ℕ → ENNReal) :
    ∑' n : ℕ, f n = f 0 + ∑' k : ℕ, f (k + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  apply le_antisymm
  · refine iSup_le fun N => ?_
    cases N with
    | zero => simp
    | succ N =>
      rw [Finset.sum_range_succ', add_comm]
      exact le_iSup (fun n => f 0 + ∑ k ∈ range n, f (k + 1)) N
  · refine iSup_le fun N => ?_
    refine le_iSup_of_le (N + 1) ?_
    rw [Finset.sum_range_succ', add_comm]

private lemma geom_measure_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hZ : IsGeomTrials P Z q) :
    P {ω | Z ω = 0} = 0 := by
  have hr0 : 0 ≤ 1 - q := by linarith
  have hr1 : 1 - q < 1 := by linarith
  have hsum_real : HasSum (fun k : ℕ => (1 - q) ^ k * q) 1 := by
    have h := (hasSum_geometric_of_lt_one hr0 hr1).mul_right q
    have hval : (1 - (1 - q))⁻¹ * q = 1 := by
      have : 1 - (1 - q) = q := by ring
      rw [this, inv_mul_cancel₀ hq0.ne']
    rwa [hval] at h
  have hsum_enn : ∑' k : ℕ, P {ω | Z ω = k + 1} = 1 := by
    have hterm : ∀ k : ℕ, P {ω | Z ω = k + 1} = ENNReal.ofReal ((1 - q) ^ k * q) := by
      intro k
      rw [← hZ.2 k, ENNReal.ofReal_toReal (measure_ne_top P _)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsum_real.summable,
        hsum_real.tsum_eq, ENNReal.ofReal_one]
  have hunion : (Set.univ : Set Ω) = ⋃ n : ℕ, {ω | Z ω = n} := by
    ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => {ω | Z ω = n}) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hmn (h1.symm.trans h2)
  have hmeas : ∀ n : ℕ, MeasurableSet {ω | Z ω = n} := fun n =>
    hZ.1 (measurableSet_singleton n)
  have htot : ∑' n : ℕ, P {ω | Z ω = n} = 1 := by
    rw [← measure_iUnion hdisj hmeas, ← hunion, measure_univ]
  rw [ennreal_tsum_zero_add] at htot
  rw [hsum_enn] at htot
  have h0 : P {ω | Z ω = 0} + 1 = 0 + 1 := by simpa using htot
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp h0

private lemma geom_expectation {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hZ : IsGeomTrials P Z q) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n)
    {S : ℝ} (hS : HasSum (fun k : ℕ => g (k + 1) * ((1 - q) ^ k * q)) S) :
    Integrable (fun ω => g (Z ω)) P ∧ ∫ ω, g (Z ω) ∂P = S := by
  have hZ0 : P {ω | Z ω = 0} = 0 := geom_measure_zero P hq0 hq1 hZ
  have hmeas_gZ : Measurable (fun ω => g (Z ω)) :=
    (measurable_of_countable g).comp hZ.1
  have hunion : (Set.univ : Set Ω) = ⋃ n : ℕ, {ω | Z ω = n} := by
    ext ω; simp
  have hdisj : Pairwise (Function.onFun Disjoint fun n : ℕ => {ω | Z ω = n}) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hmn (h1.symm.trans h2)
  have hmeas_sets : ∀ n : ℕ, MeasurableSet {ω | Z ω = n} := fun n =>
    hZ.1 (measurableSet_singleton n)
  have hlint : ∫⁻ ω, ENNReal.ofReal (g (Z ω)) ∂P = ENNReal.ofReal S := by
    rw [← setLIntegral_univ, hunion, lintegral_iUnion hmeas_sets hdisj]
    have hpiece : ∀ n : ℕ,
        ∫⁻ ω in {ω | Z ω = n}, ENNReal.ofReal (g (Z ω)) ∂P =
          ENNReal.ofReal (g n) * P {ω | Z ω = n} := by
      intro n
      have heq : ∀ ω ∈ {ω | Z ω = n}, ENNReal.ofReal (g (Z ω)) = ENNReal.ofReal (g n) := by
        intro ω hω; simp at hω; rw [hω]
      rw [setLIntegral_congr_fun (hmeas_sets n) heq, setLIntegral_const]
    simp_rw [hpiece]
    rw [ennreal_tsum_zero_add, hZ0, mul_zero, zero_add]
    have hterm : ∀ k : ℕ,
        ENNReal.ofReal (g (k + 1)) * P {ω | Z ω = k + 1} =
          ENNReal.ofReal (g (k + 1) * ((1 - q) ^ k * q)) := by
      intro k
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), hZ.2 k,
          ← ENNReal.ofReal_mul (hg (k + 1))]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun k => mul_nonneg (hg _) (mul_nonneg (pow_nonneg (by linarith) _) hq0.le))
          hS.summable, hS.tsum_eq]
  have hS0 : 0 ≤ S := by
    rw [← hS.tsum_eq]
    exact tsum_nonneg (fun k => mul_nonneg (hg _) (mul_nonneg (pow_nonneg (by linarith) _) hq0.le))
  have hint : Integrable (fun ω => g (Z ω)) P := by
    refine ⟨hmeas_gZ.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : (fun ω => ‖g (Z ω)‖ₑ) = fun ω => ENNReal.ofReal (g (Z ω)) := by
      ext ω
      rw [Real.enorm_eq_ofReal (hg (Z ω))]
    rw [hnorm, hlint]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => hg (Z ω))
        hmeas_gZ.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal hS0]

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : Ω → ℕ) (d y ε : ℝ) (l : ℕ) (hd : 0 < d) (hy : 0 ≤ y)
    (hZ : IsGeomTrials P Z (d / (y + d))) :
    Integrable (fun ω => (Z ω : ℝ)) P ∧ Integrable (fun ω => (Z ω : ℝ) ^ 2) P ∧
    ∫ ω, (Z ω : ℝ) ∂P = (y + d) / d ∧
    variance (fun ω => (Z ω : ℝ)) P = y * (y + d) / d ^ 2 ∧
    ∫ ω, (1 + ((l : ℝ) + Z ω) * ε) ^ 2 ∂P =
      (1 + ((l : ℝ) + ∫ ω, (Z ω : ℝ) ∂P) * ε) ^ 2 + variance (fun ω => (Z ω : ℝ)) P * ε ^ 2 ∧
    ∫ ω, (1 + ((l : ℝ) + Z ω) * ε) ^ 2 ∂P = (1 + aR l y d * ε) ^ 2 + bR y d * ε ^ 2 := by
  have hyd : 0 < y + d := by linarith
  set q : ℝ := d / (y + d)
  have hq0 : 0 < q := div_pos hd hyd
  have hq1 : q ≤ 1 := (div_le_one hyd).mpr (by linarith)
  have hr_eq : 1 - q = y / (y + d) := by
    dsimp [q]; field_simp [hyd.ne']; ring
  have hr0 : 0 ≤ 1 - q := by linarith
  have hr1 : 1 - q < 1 := by linarith
  -- First moment: E[Z] = (y + d) / d
  have hS1 : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ((1 - q) ^ k * q)) ((y + d) / d) := by
    have h := (hasSum_succ_mul_pow hr0 hr1).mul_right q
    have hval : 1 / (1 - (1 - q)) ^ 2 * q = (y + d) / d := by
      dsimp [q]; field_simp [hyd.ne', hd.ne']; ring
    rw [hval] at h
    exact h.congr_fun fun k => by push_cast; ring
  have ⟨hintZ, hEZ⟩ := geom_expectation P hq0 hq1 hZ (fun n => (n : ℝ)) (fun n => Nat.cast_nonneg n) hS1
  -- Second moment: E[Z^2] = (2y + d)(y + d) / d^2
  have hS2 : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ 2 * ((1 - q) ^ k * q))
      ((2 * y + d) * (y + d) / d ^ 2) := by
    have h := (hasSum_succ_sq_mul_pow hr0 hr1).mul_right q
    have hval : (1 + (1 - q)) / (1 - (1 - q)) ^ 3 * q = (2 * y + d) * (y + d) / d ^ 2 := by
      dsimp [q]; field_simp [hyd.ne', hd.ne']; ring
    rw [hval] at h
    exact h.congr_fun fun k => by push_cast; ring
  have ⟨hintZ2, hEZ2⟩ := geom_expectation P hq0 hq1 hZ (fun n => (n : ℝ) ^ 2) (fun n => sq_nonneg _) hS2
  -- MemLp Z 2 P for variance_eq_sub
  have hMemLp2 : MemLp (fun ω => (Z ω : ℝ)) 2 P := by
    rw [memLp_two_iff_integrable_sq hintZ.aestronglyMeasurable]
    exact hintZ2
  have hvar_sub : variance (fun ω => (Z ω : ℝ)) P =
      (∫ ω, (Z ω : ℝ) ^ 2 ∂P) - (∫ ω, (Z ω : ℝ) ∂P) ^ 2 := by
    simpa [Pi.pow_apply] using variance_eq_sub hMemLp2
  have hvar : variance (fun ω => (Z ω : ℝ)) P = y * (y + d) / d ^ 2 := by
    rw [hvar_sub, hEZ2, hEZ]
    field_simp [hd.ne']
    ring
  -- Expand E[(1 + (l + Z) * ε)^2]
  have hexp_fn : (fun ω => (1 + ((l : ℝ) + Z ω) * ε) ^ 2) =
      fun ω => (1 + (l : ℝ) * ε) ^ 2 + (2 * (1 + (l : ℝ) * ε) * ε) * (Z ω : ℝ) +
        ε ^ 2 * (Z ω : ℝ) ^ 2 := by
    ext ω; ring
  have hint_c : Integrable (fun _ : Ω => (1 + (l : ℝ) * ε) ^ 2) P := integrable_const _
  have hint_lin : Integrable (fun ω => (2 * (1 + (l : ℝ) * ε) * ε) * (Z ω : ℝ)) P :=
    hintZ.const_mul _
  have hint_sq : Integrable (fun ω => ε ^ 2 * (Z ω : ℝ) ^ 2) P :=
    hintZ2.const_mul _
  have hint_cl : Integrable (fun ω => (1 + (l : ℝ) * ε) ^ 2 + (2 * (1 + (l : ℝ) * ε) * ε) * (Z ω : ℝ)) P :=
    hint_c.add hint_lin
  have hEquad : ∫ ω, (1 + ((l : ℝ) + Z ω) * ε) ^ 2 ∂P =
      (1 + (l : ℝ) * ε) ^ 2 + (2 * (1 + (l : ℝ) * ε) * ε) * (∫ ω, (Z ω : ℝ) ∂P) +
        ε ^ 2 * (∫ ω, (Z ω : ℝ) ^ 2 ∂P) := by
    rw [hexp_fn, integral_add hint_cl hint_sq,
        integral_add hint_c hint_lin, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul]
  have hid1 : ∫ ω, (1 + ((l : ℝ) + Z ω) * ε) ^ 2 ∂P =
      (1 + ((l : ℝ) + ∫ ω, (Z ω : ℝ) ∂P) * ε) ^ 2 + variance (fun ω => (Z ω : ℝ)) P * ε ^ 2 := by
    rw [hEquad, hvar_sub]
    ring
  have hid2 : ∫ ω, (1 + ((l : ℝ) + Z ω) * ε) ^ 2 ∂P =
      (1 + aR l y d * ε) ^ 2 + bR y d * ε ^ 2 := by
    rw [hid1, hEZ, hvar, aR, bR]
  exact ⟨hintZ, hintZ2, hEZ, hvar, hid1, hid2⟩
