-- Prove2me | solution 1 for ParallelDiffusionLB.NearIsotropic.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:53:01.189514+00:00
-- url     : https://prove2.me/submissions/c0fb2d9c-b563-482d-a507-b19ad8b07a9f

import Definitions.hex_35.hex_fe.Def_ParallelDiffusionLB_NearIsotropic_Product

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
open ParallelDiffusionLB.NearIsotropic

theorem F9_integral_uniformFinset {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (S : Finset α) (f : α → ℝ) :
    ∫ x, f x ∂(uniformFinset S) = (S.card : ℝ)⁻¹ * ∑ x ∈ S, f x := by
  unfold uniformFinset
  rw [integral_smul_measure, integral_finsetSum_measure]
  · simp [integral_dirac, ENNReal.toReal_inv]
  · intro i _
    exact integrable_dirac (by simp)

theorem F9_logLik_le (m : ℕ) (τ : ℝ) (hτ : 0 < τ) (y : Cube m) (x : E m) :
    logLikelihood τ y x ≤ Real.log (2 ^ m) := by
  unfold logLikelihood likelihood smoothDensity cubePrior
  have hg : ∀ u : E m, 0 < gaussianDensity m τ u := by
    intro u; unfold gaussianDensity; positivity
  rw [integral_map (measurable_of_countable _).aemeasurable
    (by unfold gaussianDensity; fun_prop), F9_integral_uniformFinset]
  have hcard : ((Finset.univ : Finset (Cube m)).card : ℝ) = 2 ^ m := by
    simp [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hcard]
  have hsum : gaussianDensity m τ (x - vertex y) ≤
      ∑ y' ∈ (Finset.univ : Finset (Cube m)), gaussianDensity m τ (x - vertex y') :=
    Finset.single_le_sum (f := fun y' => gaussianDensity m τ (x - vertex y'))
      (fun i _ => (hg _).le) (Finset.mem_univ y)
  have h2 : (0:ℝ) < 2 ^ m := by positivity
  have hpos := hg (x - vertex y)
  generalize gaussianDensity m τ (x - vertex y) = g0 at hsum hpos ⊢
  generalize (∑ y' ∈ (Finset.univ : Finset (Cube m)), gaussianDensity m τ (x - vertex y')) = s at hsum ⊢
  have hs : 0 < s := lt_of_lt_of_le hpos hsum
  apply Real.log_le_log (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have : (2:ℝ) ^ m * ((2 ^ m)⁻¹ * s) = s := by field_simp
  rw [this]; exact hsum

theorem F9_informationLevel_le (τ : ℝ) (hτ : 0 < τ) : informationLevel 1 τ ≤ Real.log 2 := by
  unfold informationLevel
  simp only [Nat.cast_one, div_one]
  by_cases hi : Integrable (fun yz : Cube 1 × E 1 => logLikelihood τ yz.1 (vertex yz.1 + τ • yz.2))
      ((uniformFinset (Finset.univ : Finset (Cube 1))).prod (stdGaussian (E 1)))
  · haveI : IsProbabilityMeasure (uniformFinset (Finset.univ : Finset (Cube 1))) := by
      constructor
      unfold uniformFinset
      simp [Finset.card_univ]
      rw [ENNReal.inv_mul_cancel] <;> simp
    have := integral_mono hi (integrable_const (Real.log 2))
      (fun yz => by simpa using F9_logLik_le 1 τ hτ yz.1 (vertex yz.1 + τ • yz.2))
    simpa using this
  · rw [integral_undef hi]; positivity
theorem F9_one_le_log (d : ℝ) (hd : 3 ≤ d) : 1 ≤ Real.log d := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem F9_log_le_sqrt (d : ℝ) (hd : 0 ≤ d) : Real.log d ≤ 2 * Real.sqrt d := by
  have h := Real.log_le_rpow_div hd (by norm_num : (0:ℝ) < 1/2)
  rw [Real.sqrt_eq_rpow]; linarith

theorem F9_Yfacts (d : ℝ) (hd : 3 ≤ d) :
    0 < (d / Real.log d) ^ (1/3 : ℝ) ∧
    ((d / Real.log d) ^ (1/3 : ℝ)) ^ 3 = d / Real.log d ∧
    0 < (d ^ (2/3 : ℝ) * Real.log d ^ (1/3 : ℝ)) ∧
    (d ^ (2/3 : ℝ) * Real.log d ^ (1/3 : ℝ)) * (d / Real.log d) ^ (1/3 : ℝ) = d ∧
    (d ^ (2/3 : ℝ) * Real.log d ^ (1/3 : ℝ)) ^ 3 = d ^ 2 * Real.log d := by
  have hlg := F9_one_le_log d hd
  have hd0 : 0 < d := by linarith
  have hl0 : 0 < Real.log d := by linarith
  have cube : ∀ x : ℝ, 0 ≤ x → (x ^ (1/3 : ℝ)) ^ 3 = x := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  refine ⟨by positivity, cube _ (by positivity), by positivity, ?_, ?_⟩
  · rw [Real.div_rpow hd0.le hl0.le]
    have h1 : d ^ (2/3 : ℝ) * d ^ (1/3 : ℝ) = d := by
      rw [← Real.rpow_add hd0]; norm_num
    have h2 : 0 < Real.log d ^ (1/3 : ℝ) := by positivity
    field_simp
    linear_combination h1
  · rw [mul_pow, cube _ hl0.le]
    congr 1
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num

theorem F9_asymW (M : ℝ) (hM : 0 ≤ M) (d : ℝ) (hd : 3 ≤ d) (hs : 27 * M ^ 3 ≤ Real.sqrt d) :
    M * (1 + Real.log d) ≤ d ^ (2/3 : ℝ) * Real.log d ^ (1/3 : ℝ) := by
  obtain ⟨-, -, hW0, -, hW3⟩ := F9_Yfacts d hd
  have hlg := F9_one_le_log d hd
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ d by linarith)
  have hs1 : 1 ≤ Real.sqrt d := by rw [Real.le_sqrt] <;> linarith
  have hlog := F9_log_le_sqrt d (by linarith)
  set s := Real.sqrt d
  set W := d ^ (2/3 : ℝ) * Real.log d ^ (1/3 : ℝ)
  have key : 3 * M * s ≤ W := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hW0.le
    rw [hW3]
    have e1 : (3 * M * s) ^ 3 = 27 * M ^ 3 * s ^ 3 := by ring
    rw [e1]
    have : d ^ 2 = s ^ 4 := by rw [← hsq]; ring
    have h4 : 27 * M ^ 3 * s ^ 3 ≤ s ^ 4 := by
      have : 0 ≤ s ^ 3 := by positivity
      nlinarith
    nlinarith
  nlinarith

theorem F9_asymY (T : ℝ) (hT : 0 ≤ T) (d : ℝ) (hd : 3 ≤ d) (hs : 2 * T ^ 3 ≤ Real.sqrt d) :
    T ≤ (d / Real.log d) ^ (1/3 : ℝ) := by
  obtain ⟨hY0, hY3, -⟩ := F9_Yfacts d hd
  have hlg := F9_one_le_log d hd
  have hsq := Real.sq_sqrt (show (0:ℝ) ≤ d by linarith)
  have hs1 : 1 ≤ Real.sqrt d := by rw [Real.le_sqrt] <;> linarith
  have hlog := F9_log_le_sqrt d (by linarith)
  apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) hY0.le
  rw [hY3, le_div_iff₀ (by linarith)]
  set s := Real.sqrt d
  have : T ^ 3 * Real.log d ≤ T ^ 3 * (2 * s) := by
    apply mul_le_mul_of_nonneg_left hlog (by positivity)
  nlinarith

/-- Separation arithmetic. -/
theorem F9_sep (K Δ CHA c b mm d lg H : ℝ) (hK : 0 < K) (hΔ : 0 < Δ) (hCHA : 0 < CHA)
    (hb : 1 ≤ b) (hmm : 0 < mm) (hbm : d ≤ 2 * b * mm) (hd : 0 < d) (hlg : 1 ≤ lg)
    (hH0 : 0 ≤ H) (hH : H ≤ CHA * lg) (hcube : b ^ 3 * lg ≤ c ^ 3 * d)
    (hc1 : c ^ 3 * CHA ≤ Δ ^ 2 / (64 * K ^ 2)) (hc2 : c ^ 3 * CHA ≤ Δ / (16 * K))
    (hc3 : c ^ 3 ≤ Δ / 16) :
    K * (Real.sqrt (H / mm) + H / mm) < Δ / b - Real.log 2 / mm ∧
      Real.log 2 / mm ≤ Δ / (2 * b) := by
  have hb0 : 0 < b := by linarith
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0 : 0 < c ^ 3 := by
    have h1 : 0 < b ^ 3 * lg := by positivity
    by_contra hc; push Not at hc
    have : c ^ 3 * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hd.le
    linarith
  have key : b ^ 3 * H ≤ c ^ 3 * CHA * d := by
    calc b ^ 3 * H ≤ b ^ 3 * (CHA * lg) := by gcongr
      _ = CHA * (b ^ 3 * lg) := by ring
      _ ≤ CHA * (c ^ 3 * d) := by gcongr
      _ = _ := by ring
  have inv_mm : 1 / mm ≤ 2 * b / d := by
    rw [div_le_div_iff₀ hmm hd]; linarith
  -- b * (H/mm) ≤ 2 b^2 H / d ≤ 2 b^3 H / d
  have hA : b ^ 2 * (H / mm) ≤ 2 * c ^ 3 * CHA := by
    have : b ^ 2 * (H / mm) ≤ b ^ 2 * H * (2 * b / d) := by
      rw [show b ^ 2 * (H / mm) = b ^ 2 * H * (1 / mm) by ring]
      gcongr
    calc b ^ 2 * (H / mm) ≤ b ^ 2 * H * (2 * b / d) := this
      _ = 2 * (b ^ 3 * H) / d := by ring
      _ ≤ 2 * (c ^ 3 * CHA * d) / d := by gcongr
      _ = 2 * c ^ 3 * CHA := by field_simp
  have hHmm : 0 ≤ H / mm := by positivity
  have t2 : b * (H / mm) ≤ Δ / (8 * K) := by
    have : b * (H / mm) ≤ b ^ 2 * (H / mm) := by
      apply mul_le_mul_of_nonneg_right _ hHmm; nlinarith
    have h' : 2 * c ^ 3 * CHA ≤ Δ / (8 * K) := by
      have : Δ / (8 * K) = 2 * (Δ / (16 * K)) := by field_simp; ring
      linarith
    linarith
  have t1 : b * Real.sqrt (H / mm) ≤ Δ / (5 * K) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity)
    rw [mul_pow, Real.sq_sqrt hHmm]
    have h' : 2 * c ^ 3 * CHA ≤ (Δ / (5 * K)) ^ 2 := by
      have : (Δ / (5 * K)) ^ 2 = Δ ^ 2 / (25 * K ^ 2) := by field_simp; ring
      rw [this]
      have : Δ ^ 2 / (64 * K ^ 2) * 2 ≤ Δ ^ 2 / (25 * K ^ 2) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 ≤ Δ ^ 2 * K ^ 2 := by positivity
        nlinarith
      nlinarith
    linarith
  have t3 : b * (Real.log 2 / mm) ≤ Δ / 8 := by
    have hb3d : b ^ 3 ≤ c ^ 3 * d := by nlinarith [pow_pos hb0 3]
    have : b * (Real.log 2 / mm) ≤ b * Real.log 2 * (2 * b / d) := by
      rw [show b * (Real.log 2 / mm) = b * Real.log 2 * (1 / mm) by ring]; gcongr
    calc b * (Real.log 2 / mm) ≤ b * Real.log 2 * (2 * b / d) := this
      _ = 2 * Real.log 2 * b ^ 2 / d := by ring
      _ ≤ 2 * Real.log 2 * b ^ 3 / d := by gcongr; nlinarith
      _ ≤ 2 * Real.log 2 * (c ^ 3 * d) / d := by gcongr
      _ = 2 * Real.log 2 * c ^ 3 := by field_simp
      _ ≤ Δ / 8 := by nlinarith
  constructor
  · rw [lt_sub_iff_add_lt]
    have : K * (Real.sqrt (H / mm) + H / mm) + Real.log 2 / mm
        = (K * (b * Real.sqrt (H / mm)) + K * (b * (H / mm)) + b * (Real.log 2 / mm)) / b := by
      field_simp
    rw [this, div_lt_div_iff_of_pos_right hb0]
    have e1 : K * (b * Real.sqrt (H / mm)) ≤ Δ / 5 := by
      calc _ ≤ K * (Δ / (5 * K)) := by gcongr
        _ = Δ / 5 := by field_simp
    have e2 : K * (b * (H / mm)) ≤ Δ / 8 := by
      calc _ ≤ K * (Δ / (8 * K)) := by gcongr
        _ = Δ / 8 := by field_simp
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have : Real.log 2 / mm * (2 * b) = 2 * (b * (Real.log 2 / mm)) := by ring
    rw [this]; linarith
theorem F9_zpow_inv (d : ℕ) (hd : 1 ≤ d) (k : ℕ) (x : ℝ) (hx : 0 < x)
    (h : (d : ℝ) ^ (-(k : ℤ)) ≤ x) : 1 / x ≤ (d : ℝ) ^ k := by
  rw [zpow_neg, zpow_natCast] at h
  have hd0 : (0:ℝ) < (d:ℝ) ^ k := by positivity
  rw [div_le_iff₀ hx]
  have := mul_le_mul_of_nonneg_left h hd0.le
  rw [mul_inv_cancel₀ hd0.ne'] at this
  linarith

theorem F9_H_bounds (C_H : ℝ) (hCH : 0 < C_H) (d P a b e : ℕ) (ε ρ : ℝ) (hd1 : 1 ≤ d)
    (hP1 : 1 ≤ P) (hPa : P ≤ d ^ a) (hε : 0 < ε) (hεb : (d : ℝ) ^ (-(b : ℤ)) ≤ ε) (hε1 : ε ≤ 1)
    (hρ : 0 < ρ) (hρe : (d : ℝ) ^ (-(e : ℤ)) ≤ ρ) (hρ1 : ρ ≤ 1/10) :
    C_H * Real.log d ≤ C_H * Real.log ((d:ℝ) * P / (ε * ρ)) ∧
    C_H * Real.log ((d:ℝ) * P / (ε * ρ)) ≤ C_H * (1 + a + b + e) * Real.log d := by
  have hd0 : (0:ℝ) < d := by have : (1:ℝ) ≤ d := by exact_mod_cast hd1
                             linarith
  have hεinv := F9_zpow_inv d hd1 b ε hε hεb
  have hρinv := F9_zpow_inv d hd1 e ρ hρ hρe
  have hPd : (P:ℝ) ≤ (d:ℝ) ^ a := by exact_mod_cast hPa
  have hP1r : (1:ℝ) ≤ P := by exact_mod_cast hP1
  have hερ : ε * ρ ≤ 1 := by nlinarith
  have hερ0 : 0 < ε * ρ := by positivity
  have hHarg : (d:ℝ) ≤ (d:ℝ) * P / (ε * ρ) := by
    rw [le_div_iff₀ hερ0]; nlinarith
  constructor
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log hd0 hHarg) hCH.le
  · have h1 : (d:ℝ) * P / (ε * ρ) ≤ (d:ℝ) ^ (1 + a + b + e) := by
      have : (d:ℝ) * P / (ε * ρ) = d * P * (1 / ε) * (1 / ρ) := by field_simp
      rw [this, pow_add, pow_add, pow_add, pow_one]
      have hd0' : (0:ℝ) ≤ d := hd0.le
      gcongr
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h2 hCH.le

theorem F9_zeta (m B d b e : ℕ) (γ ε ρ : ℝ) (hγ : 0 < γ) (hd1 : 1 ≤ d) (hm : 1 ≤ m)
    (hmd : m ≤ d) (hB1 : 1 ≤ B) (hBd : B ≤ d) (hε : 0 < ε) (hεb : (d : ℝ) ^ (-(b : ℤ)) ≤ ε)
    (hρ : 0 < ρ) (hρe : (d : ℝ) ^ (-(e : ℤ)) ≤ ρ) :
    Real.log (1 / gateBudget m B ε ρ γ) ≤
      Real.log (100 + 1024 / γ ^ 2) + ((2 * e + 2 * b + 3 : ℕ) : ℝ) * Real.log d := by
  have hd0 : (0:ℝ) < d := by have : (1:ℝ) ≤ d := by exact_mod_cast hd1
                             linarith
  have hd1r : (1:ℝ) ≤ d := by exact_mod_cast hd1
  have hεinv := F9_zpow_inv d hd1 b ε hε hεb
  have hρinv := F9_zpow_inv d hd1 e ρ hρ hρe
  have hmr : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hmdr : (m:ℝ) ≤ d := by exact_mod_cast hmd
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB1
  have hBdr : (B:ℝ) ≤ d := by exact_mod_cast hBd
  unfold gateBudget localBudget
  set x := ρ ^ 2 / 100
  set y := (ε / (8 * B)) ^ 2 * γ ^ 2 / (16 * m)
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hz : 0 < min x y := lt_min hx hy
  have hinv : 1 / min x y ≤ 1 / x + 1 / y := by
    rcases min_choice x y with h | h <;> rw [h] <;> simp [one_div] <;> positivity
  have h1x : 1 / x ≤ 100 * (d:ℝ) ^ (2 * e) := by
    have : 1 / x = 100 * (1 / ρ) ^ 2 := by simp only [x]; field_simp
    rw [this, pow_mul']
    gcongr
  have h1y : 1 / y ≤ 1024 / γ ^ 2 * (d:ℝ) ^ (2 * b + 3) := by
    have : 1 / y = 1024 / γ ^ 2 * ((B:ℝ) ^ 2 * m * (1 / ε) ^ 2) := by
      simp only [y]; field_simp; ring
    rw [this]
    gcongr
    have : (d:ℝ) ^ (2 * b + 3) = d ^ 2 * d * (d ^ b) ^ 2 := by ring
    rw [this]
    have h0 : (0:ℝ) ≤ 1 / ε := by positivity
    gcongr
  have hN1 : (d:ℝ) ^ (2 * e) ≤ (d:ℝ) ^ (2 * e + 2 * b + 3) := pow_le_pow_right₀ hd1r (by omega)
  have hN2 : (d:ℝ) ^ (2 * b + 3) ≤ (d:ℝ) ^ (2 * e + 2 * b + 3) := pow_le_pow_right₀ hd1r (by omega)
  have htot : 1 / min x y ≤ (100 + 1024 / γ ^ 2) * (d:ℝ) ^ (2 * e + 2 * b + 3) := by
    have : 0 ≤ 1024 / γ ^ 2 := by positivity
    nlinarith
  have := Real.log_le_log (by positivity) htot
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
  exact this

theorem F9_exp (g mm : ℝ) (d e : ℕ) (ρ : ℝ) (hd1 : 1 ≤ d) (hρ : 0 < ρ)
    (hρe : (d : ℝ) ^ (-(e : ℤ)) ≤ ρ)
    (h : Real.log 100 + 2 * e * Real.log d ≤ g / 2 * mm) :
    Real.exp (-(g / 2) * mm) ≤ ρ ^ 2 / 100 := by
  have hd0 : (0:ℝ) < d := by have : (1:ℝ) ≤ d := by exact_mod_cast hd1
                             linarith
  have hρinv := F9_zpow_inv d hd1 e ρ hρ hρe
  have h1 : Real.exp (-(g / 2) * mm) ≤ Real.exp (-(Real.log 100 + 2 * e * Real.log d)) :=
    Real.exp_le_exp.mpr (by linarith)
  have h2 : Real.exp (Real.log 100 + 2 * e * Real.log d) = 100 * (d:ℝ) ^ (2 * e) := by
    rw [Real.exp_add, Real.exp_log (by norm_num)]
    congr 1
    rw [show (2 * (e:ℝ)) * Real.log d = ((2 * e : ℕ) : ℝ) * Real.log d by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hd0]
  rw [Real.exp_neg, h2] at h1
  refine h1.trans ?_
  have hde : (1:ℝ) ≤ (d:ℝ) ^ e * ρ := by
    rw [div_le_iff₀ hρ] at hρinv; linarith
  rw [inv_le_iff_one_le_mul₀ (by positivity), pow_mul']
  have : ρ ^ 2 / 100 * (100 * ((d:ℝ) ^ e) ^ 2) = ((d:ℝ) ^ e * ρ) ^ 2 := by ring
  rw [this]; nlinarith

theorem F9_sqrt (L0 mm γ g : ℝ) (hγ : 0 < γ) (hg : 0 < g) (hmm : 0 < mm)
    (h : 8 * L0 ≤ (γ * g / 2) ^ 2 * mm) : Real.sqrt (8 * L0 / mm) / γ ≤ g / 2 := by
  rw [div_le_iff₀ hγ]
  have : 8 * L0 / mm ≤ (γ * g / 2) ^ 2 := by rw [div_le_iff₀ hmm]; linarith
  calc Real.sqrt (8 * L0 / mm) ≤ Real.sqrt ((γ * g / 2) ^ 2) := Real.sqrt_le_sqrt this
    _ = γ * g / 2 := Real.sqrt_sq (by positivity)
    _ = g / 2 * γ := by ring

theorem F9_R (R P B d : ℕ) (ρ : ℝ) (hRB : R < B) (hBd : B ≤ d) (hP1 : 1 ≤ P) (hd1 : 1 ≤ d) :
    (R * P * B : ℝ) * hidingBudget d P ρ ≤ ρ ^ 2 / (100 * d) := by
  unfold hidingBudget
  have hd0 : (0:ℝ) < d := by have : (1:ℝ) ≤ d := by exact_mod_cast hd1
                             linarith
  have hP0 : (0:ℝ) < P := by have : (1:ℝ) ≤ P := by exact_mod_cast hP1
                             linarith
  have hRB' : (R:ℝ) * B ≤ d * d := by
    have h1 : (R:ℝ) ≤ d := by exact_mod_cast (hRB.le.trans hBd)
    have h2 : (B:ℝ) ≤ d := by exact_mod_cast hBd
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have e1 : (R * P * B : ℝ) * (ρ ^ 2 / (100 * P * (d:ℝ) ^ 3)) = (R * B) * (ρ ^ 2 / (100 * d ^ 3)) := by
    field_simp
  rw [e1]
  calc (R * B : ℝ) * (ρ ^ 2 / (100 * d ^ 3)) ≤ (d * d) * (ρ ^ 2 / (100 * d ^ 3)) := by
        gcongr
    _ = ρ ^ 2 / (100 * d) := by field_simp

theorem F9_prod (pad m B d : ℕ) (k : Fin B → ℕ) (hk : ∀ j, k j ≤ m) (κmin C : ℝ)
    (hκ : 0 < κmin) (hklo : ∀ j, (m:ℝ) * κmin ≤ k j * Real.log 2) (hd : B * m + pad = d)
    (hBm : (d:ℝ) ≤ 2 * B * m) (hC : 2 / κmin ≤ C) (hC1 : 1 ≤ C) :
    Real.exp (d / C) ≤ ((2 ^ pad * ∏ j, 2 ^ k j : ℕ) : ℝ) ∧
    ((2 ^ pad * ∏ j, 2 ^ k j : ℕ) : ℝ) ≤ Real.exp (C * d) := by
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hC0 : 0 < C := by linarith
  rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
  set N := pad + ∑ j, k j
  have hexp : ((2 ^ N : ℕ) : ℝ) = Real.exp (N * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; push_cast; rfl
  rw [hexp]
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  constructor
  · apply Real.exp_le_exp.mpr
    have hsum : (B:ℝ) * m * κmin ≤ (∑ j, k j : ℕ) * Real.log 2 := by
      push_cast
      rw [Finset.sum_mul]
      have := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hklo j)
      simpa [Finset.sum_const, Finset.card_univ, mul_assoc] using this
    have hN : ((∑ j, k j : ℕ) : ℝ) ≤ N := by
      simp only [N]; push_cast; linarith [(Nat.cast_nonneg pad : (0:ℝ) ≤ pad)]
    have h1 : (d:ℝ) * κmin / 2 ≤ N * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hN hl20.le
      nlinarith
    have h2 : (d:ℝ) / C ≤ d * κmin / 2 := by
      rw [div_le_div_iff₀ hC0 (by norm_num)]
      have : 2 ≤ C * κmin := by rwa [div_le_iff₀ hκ] at hC
      nlinarith
    linarith
  · apply Real.exp_le_exp.mpr
    have hNd : N ≤ d := by
      have : ∑ j, k j ≤ ∑ _j : Fin B, m := Finset.sum_le_sum (fun j _ => hk j)
      simp at this
      simp only [N]; nlinarith
    have : (N:ℝ) ≤ d := by exact_mod_cast hNd
    have h0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith

set_option maxHeartbeats 1000000 in
theorem F9_per_d (γ κmin κmax C_H K : ℝ) (hγ : 0 < γ)
    (hκmin : 0 < κmin) (hκ : κmin < κmax) (hκmax : κmax < informationLevel 1 γ)
    (hCH : 0 < C_H) (hK : 0 < K) (a b e : ℕ) (c M C : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hcA1 : c ^ 3 * (C_H * (1 + a + b + e)) ≤ (κmax - κmin) ^ 2 / (64 * K ^ 2))
    (hcA2 : c ^ 3 * (C_H * (1 + a + b + e)) ≤ (κmax - κmin) / (16 * K))
    (hcA3 : c ^ 3 ≤ (κmax - κmin) / 16)
    (hM2 : 2 ≤ M) (hMγ : Real.sqrt 2 * γ ≤ M)
    (hM3 : 8 * max (Real.log (100 + 1024 / γ ^ 2)) ((2 * e + 2 * b + 3 : ℕ) : ℝ) ≤
      (γ * (informationLevel 1 γ - κmax) / 2) ^ 2 * M)
    (hM4 : max (Real.log 100) (2 * e) ≤ (informationLevel 1 γ - κmax) / 2 * M)
    (hC1 : 1 ≤ C) (hC2c : 2 / c ≤ C) (hCH' : 1 / C_H ≤ C)
    (hCCHA : C_H * (1 + a + b + e) ≤ C) (hCk : 2 / κmin ≤ C)
    (d : ℕ) (hd3 : (3:ℝ) ≤ d) (hsqrtM : 27 * (2 * M) ^ 3 ≤ Real.sqrt d)
    (hsqrtT : 2 * (2 / c) ^ 3 ≤ Real.sqrt d)
    (P : ℕ) (hP1 : 1 ≤ P) (hPa : P ≤ d ^ a) (ε ρ : ℝ) (hε : 0 < ε)
    (hεb : (d : ℝ) ^ (-(b : ℤ)) ≤ ε) (hε1 : ε ≤ 1)
    (hρ : 0 < ρ) (hρe : (d : ℝ) ^ (-(e : ℤ)) ≤ ρ) (hρ1 : ρ ≤ 1/10) :
    ∃ L : Layout, ∃ n : Fin L.B → ℕ,
      L.d = d ∧ L.m = d / L.B ∧ L.pad = d - L.B * L.m ∧
      2 ≤ L.m ∧ Real.sqrt 2 * γ ≤ L.m ∧ L.sizesValid n ∧
      (∀ j, ∃ k : ℕ, n j = 2 ^ k) ∧
      (∀ j, κmin ≤ rate L.m (n j) ∧ rate L.m (n j) ≤ κmax) ∧
      (∀ j k : Fin L.B, k.val = j.val + 1 →
        (κmax - κmin) / (2 * L.B) ≤ rate L.m (n k) - rate L.m (n j)) ∧
      L.separated n (L.publicH P ε ρ C_H) K ∧
      (d / Real.log d : ℝ) ^ (1/3 : ℝ) / C ≤ L.B ∧
      (L.B : ℝ) ≤ C * (d / Real.log d : ℝ) ^ (1/3 : ℝ) ∧
      ((d : ℝ) ^ (2/3 : ℝ) * Real.log d ^ (1/3 : ℝ)) / C ≤ L.m ∧
      (L.m : ℝ) ≤ C * ((d : ℝ) ^ (2/3 : ℝ) * Real.log d ^ (1/3 : ℝ)) ∧
      Real.log d / C ≤ L.publicH P ε ρ C_H ∧
      L.publicH P ε ρ C_H ≤ C * Real.log d ∧
      Real.exp (d / C) ≤ (2 ^ L.pad * ∏ j, n j : ℕ) ∧
      ((2 ^ L.pad * ∏ j, n j : ℕ) : ℝ) ≤ Real.exp (C * d) ∧
      Real.sqrt (8 * Real.log (1 / gateBudget L.m L.B ε ρ γ) / L.m) / γ ≤
        (informationLevel 1 γ - κmax) / 2 ∧
      gateBudget L.m L.B ε ρ γ ≤ ρ ^ 2 / 100 ∧
      Real.exp (-((informationLevel 1 γ - κmax) / 2) * L.m) ≤ ρ ^ 2 / 100 ∧
      ∀ R : ℕ, R < L.B → (R * P * L.B : ℝ) * hidingBudget d P ρ ≤ ρ ^ 2 / (100 * d) := by
  have hα2 : informationLevel 1 γ ≤ Real.log 2 := F9_informationLevel_le γ hγ
  have hΔ : 0 < κmax - κmin := by linarith
  have hg : 0 < informationLevel 1 γ - κmax := by linarith
  have hCHA : 0 < C_H * (1 + a + b + e) := by positivity
  have hd0 : (0:ℝ) < d := by linarith
  have hd1n : 1 ≤ d := by
    have : (1:ℝ) ≤ d := by linarith
    exact_mod_cast this
  have hlg := F9_one_le_log (d:ℝ) hd3
  obtain ⟨hY0, hY3, hW0, hWY, hW3⟩ := F9_Yfacts (d:ℝ) hd3
  have hWM := F9_asymW (2 * M) (by positivity) d hd3 hsqrtM
  have hYT := F9_asymY (2 / c) (by positivity) d hd3 hsqrtT
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = ((d:ℝ) / Real.log d) ^ (1/3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨W, hWdef⟩ : ∃ W, W = (d:ℝ) ^ (2/3 : ℝ) * Real.log d ^ (1/3 : ℝ) := ⟨_, rfl⟩
  rw [← hYdef] at hY0 hY3 hWY hYT
  rw [← hWdef] at hW0 hWY hW3 hWM
  obtain ⟨lg, hlgdef⟩ : ∃ lg, lg = Real.log (d:ℝ) := ⟨_, rfl⟩
  rw [← hlgdef] at hlg hY3 hW3 hWM
  have hcY : 2 ≤ c * Y := by
    have : c * (2 / c) = 2 := by field_simp
    have := mul_le_mul_of_nonneg_left hYT hc0.le
    linarith
  have hYd : Y ≤ d / 2 := by
    apply le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by positivity)
    rw [hY3, div_le_iff₀ (by linarith)]
    have h9 : (9:ℝ) ≤ d * d := by nlinarith only [hd3]
    have h8 : (d:ℝ) ≤ (d/2)^3 := by
      have : ((d:ℝ)/2)^3 = d * (d * d) / 8 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left h9 hd0.le
      linarith
    have : ((d:ℝ)/2)^3 ≤ (d/2)^3 * lg := le_mul_of_one_le_right (by positivity) hlg
    linarith
  -- B
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = ⌊c * Y⌋₊ := ⟨_, rfl⟩
  have hB1 : 1 ≤ B := by rw [hBdef]; exact Nat.le_floor (by norm_cast; linarith)
  have hB0 : 0 < B := hB1
  have hbup : (B:ℝ) ≤ c * Y := by rw [hBdef]; exact Nat.floor_le (by positivity)
  have hblow : c * Y / 2 ≤ (B:ℝ) := by
    have := Nat.lt_floor_add_one (c * Y)
    rw [← hBdef] at this
    linarith
  have hcYY : c * Y ≤ Y := mul_le_of_le_one_left hY0.le hc1
  have hbd : (B:ℝ) ≤ d / 2 := by linarith
  have hb1 : (1:ℝ) ≤ B := by exact_mod_cast hB1
  have hBpos : (0:ℝ) < B := by linarith
  have hBd : B ≤ d := by
    have : (B:ℝ) ≤ d := by linarith
    exact_mod_cast this
  -- m
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = d / B := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod d B
  rw [← hmdef] at hdm
  have hmod := Nat.mod_lt d hB0
  have hBm_le : B * m ≤ d := by omega
  have hbm : (d:ℝ) ≤ 2 * B * m := by
    have h1 : (d:ℝ) = B * m + (d % B : ℕ) := by exact_mod_cast hdm.symm
    have h2 : ((d % B : ℕ) : ℝ) < B := by exact_mod_cast hmod
    linarith
  have hmup : (m:ℝ) ≤ d / B := by rw [hmdef]; exact Nat.cast_div_le
  have hmW : W ≤ 2 * c * m := by
    have : W * Y ≤ 2 * c * m * Y := by
      rw [hWY]
      have := mul_le_mul_of_nonneg_right hbup (Nat.cast_nonneg m)
      linarith
    exact le_of_mul_le_mul_right this hY0
  have hcm : c * m ≤ (m:ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg m) hc1
  have hmlow : M * (1 + lg) ≤ m := by linarith
  have hmW2 : (m:ℝ) * c ≤ 2 * W := by
    have h1 : (m:ℝ) * B ≤ d := by
      rw [le_div_iff₀ (by positivity)] at hmup; linarith
    have : (m:ℝ) * c * Y ≤ 2 * W * Y := by
      rw [mul_assoc 2 W Y, hWY]
      have := mul_le_mul_of_nonneg_left hblow (Nat.cast_nonneg m)
      linarith
    exact le_of_mul_le_mul_right this hY0
  have hmM : M ≤ (m:ℝ) := by nlinarith only [hmlow, hM2, hlg]
  have hm2 : (2:ℝ) ≤ m := by linarith
  have hm2n : 2 ≤ m := by exact_mod_cast hm2
  have hm0 : 0 < m := by omega
  have hmpos : (0:ℝ) < m := by linarith
  have hmd : m ≤ d := by
    have : m ≤ B * m := Nat.le_mul_of_pos_left m hB0
    omega
  have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- H
  obtain ⟨hH_lo, hH_hi⟩ := F9_H_bounds C_H hCH d P a b e ε ρ hd1n hP1 hPa hε hεb hε1 hρ hρe hρ1
  rw [← hlgdef] at hH_lo hH_hi
  obtain ⟨H, hHdef⟩ : ∃ H, H = C_H * Real.log ((d:ℝ) * P / (ε * ρ)) := ⟨_, rfl⟩
  rw [← hHdef] at hH_lo hH_hi
  have hH0 : 0 ≤ H := le_trans (by positivity) hH_lo
  have hcube : (B:ℝ) ^ 3 * lg ≤ c ^ 3 * d := by
    have h1 : (B:ℝ) ^ 3 ≤ (c * Y) ^ 3 := pow_le_pow_left₀ (by positivity) hbup 3
    rw [mul_pow, hY3] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ lg by linarith)
    rwa [mul_assoc, div_mul_cancel₀ _ (by linarith)] at h2
  obtain ⟨sep1, sep2⟩ := F9_sep K (κmax - κmin) (C_H * (1 + a + b + e)) c B m d lg H hK hΔ hCHA
    hb1 hmpos hbm hd0 hlg hH0 hH_hi hcube hcA1 hcA2 hcA3
  -- rates
  obtain ⟨t, htdef⟩ : ∃ t : Fin B → ℝ, ∀ j, t j = κmin + (j:ℝ) * (κmax - κmin) / B :=
    ⟨fun j => _, fun j => rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k : Fin B → ℕ, ∀ j, k j = ⌈(m:ℝ) * t j / Real.log 2⌉₊ :=
    ⟨fun j => _, fun j => rfl⟩
  have ht0 : ∀ j, κmin ≤ t j := by
    intro j; have : 0 ≤ (j:ℝ) * (κmax - κmin) / B := by positivity
    rw [htdef]; linarith
  have hk_lo : ∀ j, t j ≤ (k j : ℝ) * Real.log 2 / m := by
    intro j
    have h := Nat.le_ceil ((m:ℝ) * t j / Real.log 2)
    rw [← hkdef, div_le_iff₀ hl20] at h
    rw [le_div_iff₀ hmpos]; linarith
  have hk_hi : ∀ j, (k j : ℝ) * Real.log 2 / m < t j + Real.log 2 / m := by
    intro j
    have h := Nat.ceil_lt_add_one (show 0 ≤ (m:ℝ) * t j / Real.log 2 by
      have := ht0 j
      have : 0 ≤ t j := by linarith
      positivity)
    rw [← hkdef] at h
    have h2 : (k j : ℝ) * Real.log 2 < (m:ℝ) * t j + Real.log 2 := by
      have := mul_lt_mul_of_pos_right h hl20
      rw [add_mul, div_mul_cancel₀ _ hl20.ne', one_mul] at this
      exact this
    rw [div_lt_iff₀ hmpos, add_mul, div_mul_cancel₀ _ hmpos.ne']; linarith
  have hrate : ∀ j, rate m (2 ^ k j) = (k j : ℝ) * Real.log 2 / m := by
    intro j; unfold rate; push_cast; rw [Real.log_pow]
  have hrate_hi : ∀ j : Fin B, (k j : ℝ) * Real.log 2 / m ≤ κmax := by
    intro j
    have hj : (j:ℝ) ≤ B - 1 := by
      have : (j:ℕ) + 1 ≤ B := j.isLt
      have : ((j:ℕ):ℝ) + 1 ≤ B := by exact_mod_cast this
      linarith
    have h1 := hk_hi j
    have h2 : t j ≤ κmin + (B - 1) * (κmax - κmin) / B := by
      rw [htdef]; gcongr
    have h3 : κmin + (B - 1) * (κmax - κmin) / B = κmax - (κmax - κmin) / B := by
      field_simp; ring
    have h4 : Real.log 2 / m ≤ (κmax - κmin) / B := by
      have : (κmax - κmin) / (2 * B) ≤ (κmax - κmin) / B := by
        apply div_le_div_of_nonneg_left hΔ.le hBpos; linarith
      linarith
    linarith
  have hk_le : ∀ j, k j ≤ m := by
    intro j
    have h1 := hrate_hi j
    have h2 : (k j : ℝ) * Real.log 2 / m < Real.log 2 := by linarith
    rw [div_lt_iff₀ hmpos] at h2
    have : (k j : ℝ) < m := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_left hc hl20.le
      linarith
    exact_mod_cast this.le
  have hgap : ∀ j j' : Fin B, j'.val = j.val + 1 →
      (κmax - κmin) / B - Real.log 2 / m < (k j' : ℝ) * Real.log 2 / m - (k j : ℝ) * Real.log 2 / m := by
    intro j j' hjj
    have h1 := hk_lo j'
    have h2 := hk_hi j
    have h3 : t j' = t j + (κmax - κmin) / B := by
      rw [htdef, htdef]
      have : ((j':ℕ):ℝ) = (j:ℕ) + 1 := by exact_mod_cast hjj
      rw [this]; field_simp; ring
    linarith
  -- layout
  have hLd : (⟨B, m, d - B * m, hB0, hm0⟩ : Layout).d = d := by
    show B * m + (d - B * m) = d; omega
  have hpub : Layout.publicH ⟨B, m, d - B * m, hB0, hm0⟩ P ε ρ C_H = H := by
    unfold Layout.publicH; rw [hLd, hHdef]
  -- zeta
  have hzeta := F9_zeta m B d b e γ ε ρ hγ hd1n (by omega) hmd hB1 hBd hε hεb hρ hρe
  have hprod := F9_prod (d - B * m) m B d k hk_le κmin C hκmin
    (fun j => by
      have h1 := hk_lo j
      rw [le_div_iff₀ hmpos] at h1
      have h2 := mul_le_mul_of_nonneg_left (ht0 j) hmpos.le
      linarith)
    (by omega) hbm hCk hC1
  refine ⟨⟨B, m, d - B * m, hB0, hm0⟩, fun j => 2 ^ k j, hLd, hmdef, rfl, hm2n, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Real.sqrt 2 * γ ≤ (m:ℝ); linarith
  · intro j
    exact ⟨Nat.one_le_two_pow, Nat.pow_le_pow_right (by norm_num) (hk_le j)⟩
  · intro j; exact ⟨k j, rfl⟩
  · intro j
    show κmin ≤ rate m (2 ^ k j) ∧ rate m (2 ^ k j) ≤ κmax
    rw [hrate]
    exact ⟨(ht0 j).trans (hk_lo j), hrate_hi j⟩
  · intro j j' hjj
    show (κmax - κmin) / (2 * (B:ℝ)) ≤ rate m (2 ^ k j') - rate m (2 ^ k j)
    rw [hrate, hrate]
    have := hgap j j' hjj
    have : (κmax - κmin) / (2 * (B:ℝ)) = (κmax - κmin) / B - (κmax - κmin) / (2 * B) := by
      field_simp; ring
    linarith
  · unfold Layout.separated
    rw [hpub]
    intro j j' hjj
    show K * transitionScale m H < rate m (2 ^ k j') - rate m (2 ^ k j)
    unfold transitionScale
    rw [hrate, hrate]
    have := hgap j j' hjj
    linarith
  · show ((d:ℝ) / Real.log d) ^ (1/3 : ℝ) / C ≤ (B:ℝ)
    rw [← hYdef]
    have : Y / C ≤ Y / (2 / c) := div_le_div_of_nonneg_left hY0.le (by positivity) hC2c
    have : Y / (2 / c) = c * Y / 2 := by field_simp
    linarith
  · show (B:ℝ) ≤ C * ((d:ℝ) / Real.log d) ^ (1/3 : ℝ)
    rw [← hYdef]
    have : Y ≤ C * Y := le_mul_of_one_le_left hY0.le hC1
    linarith
  · show ((d:ℝ) ^ (2/3 : ℝ) * Real.log d ^ (1/3 : ℝ)) / C ≤ (m:ℝ)
    rw [← hWdef]
    have hCc : 2 * c ≤ C := by
      have h2c : 2 * c ≤ 2 := by linarith
      have : 2 ≤ 2 / c := by rw [le_div_iff₀ hc0]; linarith
      linarith
    have : W / C ≤ W / (2 * c) := div_le_div_of_nonneg_left hW0.le (by positivity) hCc
    have : W / (2 * c) ≤ m := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · show (m:ℝ) ≤ C * ((d:ℝ) ^ (2/3 : ℝ) * Real.log d ^ (1/3 : ℝ))
    rw [← hWdef]
    have h1 : (m:ℝ) ≤ 2 / c * W := by rw [div_mul_eq_mul_div, le_div_iff₀ hc0]; linarith
    have h2 : 2 / c * W ≤ C * W := mul_le_mul_of_nonneg_right hC2c hW0.le
    linarith
  · rw [hpub, ← hlgdef]
    have h1 : 1 / C ≤ C_H := by
      rw [div_le_iff₀ (by linarith)]
      rw [div_le_iff₀ hCH] at hCH'; linarith
    have : lg / C = lg * (1 / C) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ lg by linarith)
    linarith
  · rw [hpub, ← hlgdef]
    have := mul_le_mul_of_nonneg_right hCCHA (show 0 ≤ lg by linarith)
    linarith
  · exact hprod.1
  · exact hprod.2
  · show Real.sqrt (8 * Real.log (1 / gateBudget m B ε ρ γ) / m) / γ ≤
      (informationLevel 1 γ - κmax) / 2
    apply F9_sqrt _ _ γ _ hγ hg hmpos
    rw [← hlgdef] at hzeta
    have hA0 : 0 ≤ Real.log (100 + 1024 / γ ^ 2) := Real.log_nonneg (by
      have : 0 ≤ 1024 / γ ^ 2 := by positivity
      linarith)
    set A0 := Real.log (100 + 1024 / γ ^ 2)
    set Nr := ((2 * e + 2 * b + 3 : ℕ) : ℝ)
    have hmx1 : A0 ≤ max A0 Nr := le_max_left _ _
    have hmx2 : Nr ≤ max A0 Nr := le_max_right _ _
    have h1 : 8 * (A0 + Nr * lg) ≤ 8 * max A0 Nr * (1 + lg) := by
      have := mul_le_mul_of_nonneg_right hmx2 (show 0 ≤ lg by linarith)
      linarith
    have h2 : 8 * max A0 Nr * (1 + lg) ≤ (γ * (informationLevel 1 γ - κmax) / 2) ^ 2 * M * (1 + lg) :=
      mul_le_mul_of_nonneg_right hM3 (by linarith)
    have h3 : (γ * (informationLevel 1 γ - κmax) / 2) ^ 2 * M * (1 + lg) ≤
        (γ * (informationLevel 1 γ - κmax) / 2) ^ 2 * m := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmlow (by positivity)
    linarith
  · exact min_le_left _ _
  · show Real.exp (-((informationLevel 1 γ - κmax) / 2) * m) ≤ ρ ^ 2 / 100
    apply F9_exp _ _ d e ρ hd1n hρ hρe
    rw [← hlgdef]
    have h1 : Real.log 100 + 2 * e * lg ≤ max (Real.log 100) (2 * e) * (1 + lg) := by
      have := le_max_left (Real.log 100) (2 * (e:ℝ))
      have := le_max_right (Real.log 100) (2 * (e:ℝ))
      have h5 := mul_le_mul_of_nonneg_right this (show 0 ≤ lg by linarith)
      linarith
    have h2 := mul_le_mul_of_nonneg_right hM4 (show 0 ≤ 1 + lg by linarith)
    have h3 : (informationLevel 1 γ - κmax) / 2 * M * (1 + lg) ≤
        (informationLevel 1 γ - κmax) / 2 * m := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmlow (by linarith)
    linarith
  · intro R hR
    exact F9_R R P B d ρ hR hBd hP1 hd1n

theorem solution (γ κmin κmax C_H K : ℝ) (hγ : 0 < γ)
    (hκmin : 0 < κmin) (hκ : κmin < κmax) (hκmax : κmax < informationLevel 1 γ)
    (hCH : 0 < C_H) (hK : 0 < K) (a b e : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
    ∀ d : ℕ, d₀ ≤ d → ∀ P : ℕ, 1 ≤ P → P ≤ d ^ a →
    ∀ ε ρ : ℝ, 0 < ε → (d : ℝ) ^ (-(b : ℤ)) ≤ ε → ε ≤ 1 →
      0 < ρ → (d : ℝ) ^ (-(e : ℤ)) ≤ ρ → ρ ≤ 1/10 →
    ∃ L : Layout, ∃ n : Fin L.B → ℕ,
      L.d = d ∧ L.m = d / L.B ∧ L.pad = d - L.B * L.m ∧
      2 ≤ L.m ∧ Real.sqrt 2 * γ ≤ L.m ∧ L.sizesValid n ∧
      (∀ j, ∃ k : ℕ, n j = 2 ^ k) ∧
      (∀ j, κmin ≤ rate L.m (n j) ∧ rate L.m (n j) ≤ κmax) ∧
      (∀ j k : Fin L.B, k.val = j.val + 1 →
        (κmax - κmin) / (2 * L.B) ≤ rate L.m (n k) - rate L.m (n j)) ∧
      L.separated n (L.publicH P ε ρ C_H) K ∧
      (d / Real.log d : ℝ) ^ (1/3 : ℝ) / C ≤ L.B ∧
      (L.B : ℝ) ≤ C * (d / Real.log d : ℝ) ^ (1/3 : ℝ) ∧
      ((d : ℝ) ^ (2/3 : ℝ) * Real.log d ^ (1/3 : ℝ)) / C ≤ L.m ∧
      (L.m : ℝ) ≤ C * ((d : ℝ) ^ (2/3 : ℝ) * Real.log d ^ (1/3 : ℝ)) ∧
      Real.log d / C ≤ L.publicH P ε ρ C_H ∧
      L.publicH P ε ρ C_H ≤ C * Real.log d ∧
      Real.exp (d / C) ≤ (2 ^ L.pad * ∏ j, n j : ℕ) ∧
      ((2 ^ L.pad * ∏ j, n j : ℕ) : ℝ) ≤ Real.exp (C * d) ∧
      Real.sqrt (8 * Real.log (1 / gateBudget L.m L.B ε ρ γ) / L.m) / γ ≤
        (informationLevel 1 γ - κmax) / 2 ∧
      gateBudget L.m L.B ε ρ γ ≤ ρ ^ 2 / 100 ∧
      Real.exp (-((informationLevel 1 γ - κmax) / 2) * L.m) ≤ ρ ^ 2 / 100 ∧
      ∀ R : ℕ, R < L.B → (R * P * L.B : ℝ) * hidingBudget d P ρ ≤ ρ ^ 2 / (100 * d) := by
  have hΔ : 0 < κmax - κmin := by linarith
  have hg : 0 < informationLevel 1 γ - κmax := by linarith
  obtain ⟨CHA, hCHAdef⟩ : ∃ CHA, CHA = C_H * (1 + a + b + e) := ⟨_, rfl⟩
  have hCHA : 0 < CHA := by rw [hCHAdef]; positivity
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = min 1 (min ((κmax - κmin) ^ 2 / (64 * K ^ 2 * CHA))
      (min ((κmax - κmin) / (16 * K * CHA)) ((κmax - κmin) / 16))) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; positivity
  have hc1 : c ≤ 1 := by rw [hcdef]; exact min_le_left _ _
  have hc3c : c ^ 3 ≤ c := by
    have : c ^ 3 = c * c ^ 2 := by ring
    rw [this]; have : c ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hcA1 : c ^ 3 * CHA ≤ (κmax - κmin) ^ 2 / (64 * K ^ 2) := by
    have : c ≤ (κmax - κmin) ^ 2 / (64 * K ^ 2 * CHA) := by
      rw [hcdef]; exact (min_le_right _ _).trans (min_le_left _ _)
    have h2 : c ^ 3 * CHA ≤ (κmax - κmin) ^ 2 / (64 * K ^ 2 * CHA) * CHA := by
      apply mul_le_mul_of_nonneg_right (hc3c.trans this) hCHA.le
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hCHA.ne'] at h2
    exact h2
  have hcA2 : c ^ 3 * CHA ≤ (κmax - κmin) / (16 * K) := by
    have : c ≤ (κmax - κmin) / (16 * K * CHA) := by
      rw [hcdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 : c ^ 3 * CHA ≤ (κmax - κmin) / (16 * K * CHA) * CHA := by
      apply mul_le_mul_of_nonneg_right (hc3c.trans this) hCHA.le
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hCHA.ne'] at h2
    exact h2
  have hcA3 : c ^ 3 ≤ (κmax - κmin) / 16 := by
    refine hc3c.trans ?_
    rw [hcdef]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ, M = max 2 (max (Real.sqrt 2 * γ)
      (max (8 * max (Real.log (100 + 1024 / γ ^ 2)) ((2 * e + 2 * b + 3 : ℕ) : ℝ) /
        (γ * (informationLevel 1 γ - κmax) / 2) ^ 2)
      (max (Real.log 100) (2 * e) / ((informationLevel 1 γ - κmax) / 2)))) := ⟨_, rfl⟩
  have hM2 : 2 ≤ M := by rw [hMdef]; exact le_max_left _ _
  have hMγ : Real.sqrt 2 * γ ≤ M := by
    rw [hMdef]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hM3 : 8 * max (Real.log (100 + 1024 / γ ^ 2)) ((2 * e + 2 * b + 3 : ℕ) : ℝ) ≤
      (γ * (informationLevel 1 γ - κmax) / 2) ^ 2 * M := by
    have h : 8 * max (Real.log (100 + 1024 / γ ^ 2)) ((2 * e + 2 * b + 3 : ℕ) : ℝ) /
        (γ * (informationLevel 1 γ - κmax) / 2) ^ 2 ≤ M := by
      rw [hMdef]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [div_le_iff₀ (by positivity)] at h; linarith
  have hM4 : max (Real.log 100) (2 * e) ≤ (informationLevel 1 γ - κmax) / 2 * M := by
    have h : max (Real.log 100) (2 * (e:ℝ)) / ((informationLevel 1 γ - κmax) / 2) ≤ M := by
      rw [hMdef]; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [div_le_iff₀ (by positivity)] at h; linarith
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max 1 (max (2 / c) (max (1 / C_H) (max CHA (2 / κmin)))) :=
    ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by rw [hCdef]; exact le_max_left _ _
  have hC2c : 2 / c ≤ C := by rw [hCdef]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hCH' : 1 / C_H ≤ C := by
    rw [hCdef]; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hCCHA : CHA ≤ C := by
    rw [hCdef]; exact (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hCk : 2 / κmin ≤ C := by
    rw [hCdef]; exact (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ, D = max 3 (max ((27 * (2 * M) ^ 3) ^ 2) ((2 * (2 / c) ^ 3) ^ 2)) :=
    ⟨_, rfl⟩
  refine ⟨C, hC1, ⌈D⌉₊, ?_, ?_⟩
  · have h3 : (3:ℝ) ≤ D := by rw [hDdef]; exact le_max_left _ _
    have : (3:ℝ) ≤ (⌈D⌉₊ : ℝ) := h3.trans (Nat.le_ceil D)
    have : (3:ℕ) ≤ ⌈D⌉₊ := by exact_mod_cast this
    omega
  intro d hd P hP1 hPa ε ρ hε hεb hε1 hρ hρe hρ1
  have hdD : D ≤ (d : ℝ) := Nat.ceil_le.mp hd
  have hd3 : (3:ℝ) ≤ d := by
    have : (3:ℝ) ≤ D := by rw [hDdef]; exact le_max_left _ _
    linarith
  have hd0 : (0:ℝ) ≤ d := by linarith
  have hsqrtM : 27 * (2 * M) ^ 3 ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by positivity) hd0]
    have : (27 * (2 * M) ^ 3) ^ 2 ≤ D := by
      rw [hDdef]; exact (le_max_left _ _).trans (le_max_right _ _)
    linarith
  have hsqrtT : 2 * (2 / c) ^ 3 ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by positivity) hd0]
    have : (2 * (2 / c) ^ 3) ^ 2 ≤ D := by
      rw [hDdef]; exact (le_max_right _ _).trans (le_max_right _ _)
    linarith
  rw [hCHAdef] at hcA1 hcA2 hCCHA
  exact F9_per_d γ κmin κmax C_H K hγ hκmin hκ hκmax hCH hK a b e c M C hc0 hc1 hcA1 hcA2 hcA3
    hM2 hMγ hM3 hM4 hC1 hC2c hCH' hCCHA hCk d hd3 hsqrtM hsqrtT P hP1 hPa ε ρ hε hεb hε1 hρ hρe hρ1
