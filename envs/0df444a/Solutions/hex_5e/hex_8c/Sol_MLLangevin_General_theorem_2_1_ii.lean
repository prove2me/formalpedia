-- Prove2me | solution 1 for MLLangevin.General.theorem_2_1_ii
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:09:10.550171+00:00
-- url     : https://prove2.me/submissions/c5cb44d5-e843-49b7-965e-17cd21d74405

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting
import Theorems.hex_e5.hex_98.Thm_MLLangevin_General_proposition_3_1


namespace MLLangevin.General

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {d : ℕ}

lemma lipConst_spec {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) :
    0 ≤ lipConst f ∧ ∀ x y, |f x - f y| ≤ lipConst f * ‖x - y‖ := by
  obtain ⟨K, hK⟩ := hf
  have hne : ({K : ℝ | 0 ≤ K ∧ ∀ x y, |f x - f y| ≤ K * ‖x - y‖} : Set ℝ).Nonempty := by
    refine ⟨K, K.2, fun x y => ?_⟩
    have := hK.dist_le_mul x y
    simpa [Real.dist_eq, dist_eq_norm] using this
  have hbdd : BddBelow ({K : ℝ | 0 ≤ K ∧ ∀ x y, |f x - f y| ≤ K * ‖x - y‖} : Set ℝ) :=
    ⟨0, fun K hK => hK.1⟩
  refine ⟨le_csInf hne (fun K hK => hK.1), fun x y => ?_⟩
  by_cases hxy : x = y
  · simp [hxy]
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have : |f x - f y| / ‖x - y‖ ≤ lipConst f := by
    apply le_csInf hne
    intro K hK
    rw [div_le_iff₀ hpos]
    exact hK.2 x y
  rwa [div_le_iff₀ hpos] at this

lemma lipConst_nonneg {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) : 0 ≤ lipConst f :=
  (lipConst_spec hf).1

lemma abs_sub_le_lipConst {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) (x y : Rd d) :
    |f x - f y| ≤ lipConst f * ‖x - y‖ := (lipConst_spec hf).2 x y

lemma lipConst_continuous {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) : Continuous f := by
  obtain ⟨K, hK⟩ := hf; exact hK.continuous

section L2

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma integral_sq_eq_lpNorm_sq {u : Ω → ℝ} (hu : MemLp u 2 P) :
    ∫ ω, u ω ^ 2 ∂P = lpNorm u 2 P ^ 2 := by
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hu.1]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs]
  have hnn : 0 ≤ ∫ ω, |u ω| ^ (2 : ℝ) ∂P := integral_nonneg (fun _ => by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

lemma abs_integral_mul_le_lpNorm {u v : Ω → ℝ} (hu : MemLp u 2 P) (hv : MemLp v 2 P) :
    |∫ ω, u ω * v ω ∂P| ≤ lpNorm u 2 P * lpNorm v 2 P := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have h := integral_mul_norm_le_Lp_mul_Lq hpq (by simpa using hu) (by simpa using hv)
  rw [lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hu.1,
    lpNorm_eq_integral_norm_rpow_toReal two_ne_zero ENNReal.ofNat_ne_top hv.1]
  simp only [ENNReal.toReal_ofNat]
  have e : ∀ w : Ω → ℝ, (∫ a, ‖w a‖ ^ (2:ℝ) ∂P) ^ (1 / (2:ℝ)) = (∫ a, ‖w a‖ ^ (2:ℝ) ∂P) ^ (1 / (2:ℝ)) :=
    fun _ => rfl
  refine le_trans ?_ (h.trans (le_of_eq ?_))
  swap
  · norm_num
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  congr 1; funext ω; simp [abs_mul]

lemma lpNorm_nonneg' (u : Ω → ℝ) : 0 ≤ lpNorm u 2 P := lpNorm_nonneg

/-- variance is at most the second moment around any constant -/
lemma variance_le_lpNorm_sub_sq [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : MemLp A 2 P) (c : ℝ) :
    variance A P ≤ lpNorm (fun ω => A ω - c) 2 P ^ 2 := by
  have h1 : variance A P = variance (fun ω => A ω - c) P :=
    (variance_sub_const hA.1 c).symm
  rw [h1]
  have hm : MemLp (fun ω => A ω - c) 2 P := hA.sub (memLp_const c)
  refine (variance_le_expectation_sq hm.1).trans (le_of_eq ?_)
  rw [← integral_sq_eq_lpNorm_sq hm]
  rfl

lemma lpNorm_sub_integral_sq [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : MemLp A 2 P) :
    lpNorm (fun ω => A ω - ∫ ω', A ω' ∂P) 2 P ^ 2 = variance A P := by
  have hm : MemLp (fun ω => A ω - ∫ ω', A ω' ∂P) 2 P := hA.sub (memLp_const _)
  rw [variance_eq_integral hA.1.aemeasurable, ← integral_sq_eq_lpNorm_sq hm]

lemma lpNorm_sub_integral_le [IsProbabilityMeasure P] {A : Ω → ℝ} (hA : MemLp A 2 P) (c : ℝ) :
    lpNorm (fun ω => A ω - ∫ ω', A ω' ∂P) 2 P ≤ lpNorm (fun ω => A ω - c) 2 P := by
  have h := variance_le_lpNorm_sub_sq hA c
  rw [← lpNorm_sub_integral_sq hA] at h
  exact (sq_le_sq₀ lpNorm_nonneg lpNorm_nonneg).mp h

/-- covariance as a centred product -/
lemma covariance_eq_integral_centered_mul [IsProbabilityMeasure P] {A B : Ω → ℝ}
    (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    cov[A, B; P] = ∫ ω, (A ω - ∫ ω', A ω' ∂P) * B ω ∂P := by
  rw [covariance]
  have hAc : MemLp (fun ω => A ω - ∫ ω', A ω' ∂P) 2 P := hA.sub (memLp_const _)
  have hi1 : Integrable (fun ω => (A ω - ∫ ω', A ω' ∂P) * B ω) P := hAc.integrable_mul hB
  have hi2 : Integrable (fun ω => (A ω - ∫ ω', A ω' ∂P) * (∫ ω', B ω' ∂P)) P :=
    (hAc.integrable one_le_two).mul_const _
  have : ∀ ω, (A ω - ∫ ω', A ω' ∂P) * (B ω - ∫ ω', B ω' ∂P)
      = (A ω - ∫ ω', A ω' ∂P) * B ω - (A ω - ∫ ω', A ω' ∂P) * (∫ ω', B ω' ∂P) := fun ω => by ring
  simp_rw [this]
  rw [integral_sub hi1 hi2, integral_mul_const, integral_sub (hA.integrable one_le_two)
    (integrable_const _)]
  simp

/-- Cauchy–Schwarz for covariance -/
lemma abs_covariance_le [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA : MemLp A 2 P)
    (hB : MemLp B 2 P) (cA cB : ℝ) :
    |cov[A, B; P]| ≤ lpNorm (fun ω => A ω - cA) 2 P * lpNorm (fun ω => B ω - cB) 2 P := by
  rw [covariance]
  refine (abs_integral_mul_le_lpNorm (hA.sub (memLp_const _)) (hB.sub (memLp_const _))).trans ?_
  exact mul_le_mul (lpNorm_sub_integral_le hA cA) (lpNorm_sub_integral_le hB cB) lpNorm_nonneg
    lpNorm_nonneg

end L2

end MLLangevin.General


namespace MLLangevin.General

lemma Reps_facts {r₀ δ ε : ℝ} (hr₀ : 1 ≤ r₀) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1) :
    1 ≤ Reps r₀ δ ε ∧ r₀ / ε ≤ (2 : ℝ) ^ ((Reps r₀ δ ε : ℝ) * δ) ∧
      (2 : ℝ) ^ ((Reps r₀ δ ε : ℝ) * δ) ≤ (2 : ℝ) ^ δ * (r₀ / ε) := by
  have hq : 1 < r₀ / ε := by rw [lt_div_iff₀ hε]; linarith
  have hlog : 0 < Real.logb 2 (r₀ / ε) := Real.logb_pos (by norm_num) hq
  set x := Real.logb 2 (r₀ / ε) / δ with hx
  have hx0 : 0 < x := div_pos hlog hδ
  have hR1 : (x : ℝ) ≤ Reps r₀ δ ε := Nat.le_ceil x
  have hR2 : (Reps r₀ δ ε : ℝ) < x + 1 := Nat.ceil_lt_add_one hx0.le
  have h2x : (2 : ℝ) ^ (x * δ) = r₀ / ε := by
    rw [hx, div_mul_cancel₀ _ hδ.ne', Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · have : (0 : ℝ) < Reps r₀ δ ε := lt_of_lt_of_le hx0 hR1
    exact_mod_cast this
  · rw [← h2x]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hR1 hδ.le)
  · rw [← h2x, ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith

lemma levelStep_rpow_le {γ₀ r₀ δ ε : ℝ} (hγ₀ : 0 < γ₀) (hr₀ : 1 ≤ r₀) (hδ : 0 < δ) (hε : 0 < ε)
    (hε1 : ε < 1) : levelStep γ₀ (Reps r₀ δ ε) ^ δ ≤ γ₀ ^ δ * ε / r₀ := by
  obtain ⟨-, h2, -⟩ := Reps_facts hr₀ hδ hε hε1
  set R := Reps r₀ δ ε
  have h2R : (0 : ℝ) < 2 ^ R := by positivity
  unfold levelStep
  rw [Real.div_rpow hγ₀.le h2R.le, ← Real.rpow_natCast_mul (by norm_num)]
  have hpos : 0 < (2 : ℝ) ^ ((R : ℝ) * δ) := by positivity
  have hγδ : 0 < γ₀ ^ δ := Real.rpow_pos_of_pos hγ₀ δ
  rw [div_le_div_iff₀ hpos (by linarith)]
  have : r₀ ≤ ε * (2 : ℝ) ^ ((R : ℝ) * δ) := by
    rw [div_le_iff₀ hε] at h2; linarith
  nlinarith

/-- `2^{(1+𝔞)/2 · R} ≤ 3 (r₀/ε)^p` with `p = (1+𝔞)/(2δ)` -/
lemma two_pow_Reps_le {𝔞 r₀ δ ε : ℝ} (h𝔞2 : 𝔞 ≤ 2) (h𝔞1 : 1 ≤ 𝔞) (hr₀ : 1 ≤ r₀) (hδ : 0 < δ)
    (hε : 0 < ε) (hε1 : ε < 1) :
    (2 : ℝ) ^ ((1 + 𝔞) / 2 * (Reps r₀ δ ε : ℝ)) ≤ 3 * (r₀ / ε) ^ ((1 + 𝔞) / (2 * δ)) := by
  obtain ⟨-, -, h3⟩ := Reps_facts hr₀ hδ hε hε1
  set R := Reps r₀ δ ε
  set p := (1 + 𝔞) / (2 * δ) with hp
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have he : (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) = ((2 : ℝ) ^ ((R : ℝ) * δ)) ^ p := by
    rw [← Real.rpow_mul (by norm_num)]; congr 1; rw [hp]; field_simp
  rw [he]
  have hq : 0 < r₀ / ε := by positivity
  calc ((2 : ℝ) ^ ((R : ℝ) * δ)) ^ p ≤ ((2 : ℝ) ^ δ * (r₀ / ε)) ^ p :=
        Real.rpow_le_rpow (by positivity) h3 hp0
    _ = (2 : ℝ) ^ ((1 + 𝔞) / 2) * (r₀ / ε) ^ p := by
        rw [Real.mul_rpow (by positivity) hq.le, ← Real.rpow_mul (by norm_num)]
        congr 2; rw [hp]; field_simp
    _ ≤ 3 * (r₀ / ε) ^ p := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have : (2 : ℝ) ^ ((1 + 𝔞) / 2) ≤ 2 ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h32 : (2 : ℝ) ^ ((3 : ℝ) / 2) ≤ 3 := by
          have hs : ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 8 := by
            rw [← Real.rpow_mul_natCast (by norm_num)]; norm_num
          nlinarith [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) ((3 : ℝ) / 2)]
        linarith

lemma da_pos {𝔞 : ℝ} (h1 : 1 ≤ 𝔞) : 0 < da 𝔞 := by
  unfold da; split_ifs with h
  · have : 0 < 𝔞 - 1 := by linarith
    positivity
  · norm_num

lemma one_le_da {𝔞 : ℝ} (h2 : 𝔞 ≤ 2) : 1 ≤ da 𝔞 := by
  unfold da; split_ifs with h
  · have h0' : 0 < 𝔞 - 1 := by linarith
    have h0 : 0 < (𝔞 - 1) ^ 2 := by positivity
    rw [le_inv_comm₀ (by norm_num) h0]; simp only [inv_one]; nlinarith
  · exact le_rfl

lemma exp_tau_le {𝔞 α δ r₀ c₄ ε τ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hε : 0 < ε) (hε1 : ε < 1)
    (h : tau1 𝔞 α δ * |Real.log ε| + tau2 𝔞 α δ r₀ c₄ ≤ τ) :
    Real.exp (-α * τ)
      ≤ ε ^ (2 * ((1 + 𝔞) / (2 * δ)) - 2) * Real.exp (-α * tau2 𝔞 α δ r₀ c₄) := by
  have hlog : |Real.log ε| = -Real.log ε := abs_of_neg (Real.log_neg hε hε1)
  have h1 : Real.exp (-α * τ)
      ≤ Real.exp (-α * (tau1 𝔞 α δ * |Real.log ε| + tau2 𝔞 α δ r₀ c₄)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  refine h1.trans (le_of_eq ?_)
  rw [Real.rpow_def_of_pos hε, ← Real.exp_add]
  congr 1
  rw [hlog]; unfold tau1; field_simp; ring

lemma exp_tau2_le {𝔞 α δ r₀ c₄ : ℝ} (hα : 0 < α) (hc₄ : 0 < c₄) (hda : 0 < da 𝔞)
    (hr₀ : 1 ≤ r₀) :
    Real.exp (-α * tau2 𝔞 α δ r₀ c₄) ≤ da 𝔞 * c₄ / r₀ ^ ((1 + 𝔞) / (2 * δ)) := by
  set y := r₀ ^ ((1 + 𝔞) / (2 * δ)) * (da 𝔞 * c₄)⁻¹ with hy
  have hr : 0 < r₀ ^ ((1 + 𝔞) / (2 * δ)) := Real.rpow_pos_of_pos (by linarith) _
  have hy0 : 0 < y := by positivity
  have ht : α⁻¹ * Real.log y ≤ tau2 𝔞 α δ r₀ c₄ := le_max_right _ _
  have h1 : -α * tau2 𝔞 α δ r₀ c₄ ≤ -Real.log y := by
    have := mul_le_mul_of_nonneg_left ht hα.le
    rw [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at this
    linarith
  refine (Real.exp_le_exp.mpr h1).trans (le_of_eq ?_)
  rw [Real.exp_neg, Real.exp_log hy0, hy]
  field_simp

lemma term3_le {cu k c₄ α 𝔞 δ r₀ 𝔱 ε τ T₀ : ℝ} (hcu : 0 ≤ cu) (hk : 0 ≤ k) (hkc : k ≤ c₄)
    (hα : 0 < α) (h𝔞1 : 1 ≤ 𝔞) (h𝔞2 : 𝔞 ≤ 2) (hδ1 : 0 < δ) (hδ2 : δ ≤ 1) (hr₀ : 1 ≤ r₀)
    (h𝔱 : 0 < 𝔱) (ht0 : da 𝔞 / α * c₄ ^ 2 ≤ 𝔱) (hε : 0 < ε) (hε1 : ε < 1)
    (hτ : tau1 𝔞 α δ * |Real.log ε| + tau2 𝔞 α δ r₀ c₄ ≤ τ) (hT : 𝔱 * ε⁻¹ ^ 2 ≤ T₀) :
    cu * k / (α * T₀) * Real.exp (-α * τ) * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (Reps r₀ δ ε : ℝ))
      ≤ 3 * cu * ε := by
  have hT0 : 0 < T₀ := lt_of_lt_of_le (by positivity) hT
  have hαT : 0 < α * T₀ := mul_pos hα hT0
  rcases eq_or_lt_of_le (hk.trans hkc) with hc0 | hc0
  · have : k = 0 := le_antisymm (hc0 ▸ hkc) hk
    rw [this]; simp; positivity
  set p := (1 + 𝔞) / (2 * δ) with hp
  have hp1 : 1 ≤ p := by rw [hp, le_div_iff₀ (by positivity)]; linarith
  have hda := da_pos h𝔞1
  have hE := exp_tau_le (𝔞 := 𝔞) (r₀ := r₀) (c₄ := c₄) hα hδ1 hε hε1 hτ
  have hE2 := exp_tau2_le (δ := δ) hα hc0 hda hr₀
  have h2R := two_pow_Reps_le h𝔞2 h𝔞1 hr₀ hδ1 hε hε1
  have hrp : 0 < r₀ ^ p := Real.rpow_pos_of_pos (by linarith) _
  have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε _
  have hε2p : ε ^ (2 * p - 2) = (ε ^ p) ^ 2 / ε ^ 2 := by
    rw [Real.rpow_sub hε, Real.rpow_mul hε.le]; norm_num
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le, ← Real.rpow_natCast (ε ^ p),
      ← Real.rpow_mul hε.le]; ring_nf
  have hqp : (r₀ / ε) ^ p = r₀ ^ p / ε ^ p := Real.div_rpow (by linarith) hε.le _
  -- combine
  have hA : 0 ≤ cu * k / (α * T₀) := by positivity
  have hX : Real.exp (-α * τ) * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (Reps r₀ δ ε : ℝ))
      ≤ 3 * da 𝔞 * c₄ * ε ^ p / ε ^ 2 := by
    calc Real.exp (-α * τ) * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (Reps r₀ δ ε : ℝ))
        ≤ (ε ^ (2 * p - 2) * (da 𝔞 * c₄ / r₀ ^ p)) * (3 * (r₀ / ε) ^ p) := by
          apply mul_le_mul _ h2R (by positivity) (by positivity)
          exact hE.trans (mul_le_mul_of_nonneg_left hE2 (by positivity))
      _ = 3 * da 𝔞 * c₄ * ε ^ p / ε ^ 2 := by
          rw [hε2p, hqp]; field_simp
  calc cu * k / (α * T₀) * Real.exp (-α * τ) * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (Reps r₀ δ ε : ℝ))
      = cu * k / (α * T₀) * (Real.exp (-α * τ) * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (Reps r₀ δ ε : ℝ))) := by
        ring
    _ ≤ cu * k / (α * T₀) * (3 * da 𝔞 * c₄ * ε ^ p / ε ^ 2) := mul_le_mul_of_nonneg_left hX hA
    _ ≤ 3 * cu * ε := by
        -- k c₄ da ≤ α 𝔱, 1/T₀ ≤ ε²/𝔱, ε^p ≤ ε
        have hkc4 : k * (da 𝔞 * c₄) ≤ α * 𝔱 := by
          have : da 𝔞 * c₄ ^ 2 ≤ α * 𝔱 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hα] at ht0; linarith
          have := mul_le_mul_of_nonneg_right hkc (by positivity : (0:ℝ) ≤ da 𝔞 * c₄)
          nlinarith
        have hεp1 : ε ^ p ≤ ε := by
          have := Real.rpow_le_rpow_of_exponent_ge hε hε1.le hp1
          simpa using this
        have hTε : 𝔱 ≤ T₀ * ε ^ 2 := by
          have : 𝔱 * ε⁻¹ ^ 2 * ε ^ 2 = 𝔱 := by field_simp
          nlinarith [sq_nonneg ε]
        rw [show cu * k / (α * T₀) * (3 * da 𝔞 * c₄ * ε ^ p / ε ^ 2)
            = 3 * cu * (k * (da 𝔞 * c₄)) * ε ^ p / (α * T₀ * ε ^ 2) by ring]
        rw [div_le_iff₀ (by positivity)]
        have h1 : 3 * cu * (k * (da 𝔞 * c₄)) * ε ^ p ≤ 3 * cu * (α * 𝔱) * ε := by
          have : 0 ≤ k * (da 𝔞 * c₄) := by positivity
          have := mul_le_mul hkc4 hεp1 hεp.le (by positivity)
          nlinarith
        have h2 : 3 * cu * (α * 𝔱) * ε ≤ 3 * cu * ε * (α * T₀ * ε ^ 2) := by
          have : 0 ≤ 3 * cu * α * ε := by positivity
          nlinarith
        linarith

lemma rpow_log_le_one {γ₀ 𝔞 : ℝ} (hγ₀ : 0 < γ₀) (hγ₀2 : γ₀ ≤ 1 / 2) (h𝔞1 : 1 ≤ 𝔞) :
    0 ≤ γ₀ ^ 𝔞 * Real.log γ₀⁻¹ ∧ γ₀ ^ 𝔞 * Real.log γ₀⁻¹ ≤ 1 := by
  have hℓ0 : 0 ≤ Real.log γ₀⁻¹ :=
    Real.log_nonneg (by rw [le_inv_comm₀ (by norm_num) hγ₀]; linarith)
  have hγa : γ₀ ^ 𝔞 ≤ γ₀ := by
    have := Real.rpow_le_rpow_of_exponent_ge hγ₀ (by linarith) h𝔞1
    simpa using this
  have hγa0 : 0 ≤ γ₀ ^ 𝔞 := Real.rpow_nonneg hγ₀.le _
  refine ⟨mul_nonneg hγa0 hℓ0, ?_⟩
  have hl : Real.log γ₀⁻¹ ≤ γ₀⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hγ₀)
  calc γ₀ ^ 𝔞 * Real.log γ₀⁻¹ ≤ γ₀ * Real.log γ₀⁻¹ := mul_le_mul_of_nonneg_right hγa hℓ0
    _ ≤ γ₀ * (γ₀⁻¹ - 1) := mul_le_mul_of_nonneg_left hl hγ₀.le
    _ ≤ 1 := by rw [mul_sub, mul_inv_cancel₀ hγ₀.ne']; linarith

lemma term1_le {cu α 𝔞 γ₀ c₂ c₄ 𝔱 ε T₀ : ℝ} (R : ℕ) (hR : 1 ≤ R) (hcu : 0 ≤ cu) (hα : 0 < α)
    (h𝔞1 : 1 ≤ 𝔞) (h𝔞2 : 𝔞 ≤ 2) (hγ₀ : 0 < γ₀) (hγ₀2 : γ₀ ≤ 1 / 2) (h𝔱 : 0 < 𝔱)
    (ht0 : t0 𝔞 α c₂ c₄ γ₀ ≤ 𝔱) (hε : 0 < ε)
    (hT₀ : T₀ = if 1 < 𝔞 then 𝔱 * ε⁻¹ ^ 2 else 𝔱 * ε⁻¹ ^ 2 * (R : ℝ) ^ 2) :
    cu / (α * T₀) * (c₄ ^ 2 + max (c₂ ^ 2) (c₂ * c₄) * γ₀ ^ 𝔞 * Real.log γ₀⁻¹ * minTerm 𝔞 R)
      ≤ 2 * cu * ε ^ 2 := by
  obtain ⟨hx0, hx1⟩ := rpow_log_le_one hγ₀ hγ₀2 h𝔞1
  set x := γ₀ ^ 𝔞 * Real.log γ₀⁻¹ with hx
  set m := max (c₂ ^ 2 * γ₀ ^ 𝔞 * Real.log γ₀⁻¹) (c₄ ^ 2) with hm
  have hda := da_pos h𝔞1
  have hda1 := one_le_da h𝔞2
  have hm' : da 𝔞 * m ≤ α * 𝔱 := by
    unfold t0 at ht0; rw [← hm, div_mul_eq_mul_div, div_le_iff₀ hα] at ht0; linarith
  have hm0 : 0 ≤ m := le_trans (sq_nonneg c₄) (le_max_right _ _)
  have hm1 : m ≤ α * 𝔱 := by nlinarith
  have hc4m : c₄ ^ 2 ≤ m := le_max_right _ _
  have hc2m : c₂ ^ 2 * x ≤ m := by rw [hx, ← mul_assoc]; exact le_max_left _ _
  have hDx : max (c₂ ^ 2) (c₂ * c₄) * x ≤ m := by
    rcases le_total (c₂ ^ 2) (c₂ * c₄) with h | h
    · rw [max_eq_right h]
      have : c₂ * c₄ * x ≤ (c₂ ^ 2 * x + c₄ ^ 2 * x) / 2 := by nlinarith [sq_nonneg (c₂ - c₄)]
      have : c₄ ^ 2 * x ≤ c₄ ^ 2 := mul_le_of_le_one_right (sq_nonneg _) hx1
      have : m ≥ (c₂ ^ 2 * x + c₄ ^ 2) / 2 := by
        have := max_le_iff.mp (le_refl m); linarith
      linarith
    · rw [max_eq_left h]; exact hc2m
  have hDx0 : 0 ≤ max (c₂ ^ 2) (c₂ * c₄) * x :=
    mul_nonneg (le_trans (sq_nonneg _) (le_max_left _ _)) hx0
  have hS : c₄ ^ 2 + max (c₂ ^ 2) (c₂ * c₄) * γ₀ ^ 𝔞 * Real.log γ₀⁻¹ * minTerm 𝔞 R
      = c₄ ^ 2 + (max (c₂ ^ 2) (c₂ * c₄) * x) * minTerm 𝔞 R := by rw [hx]; ring
  rw [hS]
  -- common form: T₀ = 𝔱 ε⁻² K with S ≤ 2 α 𝔱 K
  have hR1 : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith
  obtain ⟨K, hK0, hTK, hSK⟩ : ∃ K : ℝ, 0 < K ∧ T₀ = 𝔱 * ε⁻¹ ^ 2 * K ∧
      c₄ ^ 2 + (max (c₂ ^ 2) (c₂ * c₄) * x) * minTerm 𝔞 R ≤ 2 * (α * 𝔱) * K := by
    by_cases h : 1 < 𝔞
    · refine ⟨1, one_pos, by rw [hT₀, if_pos h, mul_one], ?_⟩
      have hmt : minTerm 𝔞 R ≤ da 𝔞 := by
        unfold minTerm da; rw [if_neg (by linarith), if_pos h]; exact min_le_left _ _
      have hmt0 : 0 ≤ minTerm 𝔞 R := by
        unfold minTerm; rw [if_neg (by linarith)]
        exact le_min (by positivity) (by positivity)
      have : (max (c₂ ^ 2) (c₂ * c₄) * x) * minTerm 𝔞 R ≤ m * da 𝔞 :=
        mul_le_mul hDx hmt hmt0 hm0
      nlinarith
    · have h1 : 𝔞 = 1 := le_antisymm (not_lt.mp h) h𝔞1
      refine ⟨(R : ℝ) ^ 2, by positivity, by rw [hT₀, if_neg h], ?_⟩
      have hmt : minTerm 𝔞 R = (R : ℝ) ^ 2 := by unfold minTerm; rw [if_pos h1]
      rw [hmt]
      have : (max (c₂ ^ 2) (c₂ * c₄) * x) * (R : ℝ) ^ 2 ≤ α * 𝔱 * (R : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right (hDx.trans hm1) (by positivity)
      nlinarith
  rw [hTK]
  have hpos : 0 < α * (𝔱 * ε⁻¹ ^ 2 * K) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  have e : 2 * cu * ε ^ 2 * (α * (𝔱 * ε⁻¹ ^ 2 * K)) = cu * (2 * (α * 𝔱) * K) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hSK hcu

end MLLangevin.General


namespace MLLangevin.General

lemma levelStep_succ (γ₀ : ℝ) (r : ℕ) : levelStep γ₀ r / 2 = levelStep γ₀ (r + 1) := by
  unfold levelStep; rw [pow_succ, div_div]

lemma levelStep_pos {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (r : ℕ) : 0 < levelStep γ₀ r := by
  unfold levelStep; positivity

lemma levelStep_le {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (r : ℕ) : levelStep γ₀ r ≤ γ₀ := by
  unfold levelStep
  exact div_le_self hγ₀.le (one_le_pow₀ (by norm_num))

lemma geomHorizon_pos {T₀ : ℝ} (hT₀ : 0 < T₀) (𝔞 : ℝ) (r : ℕ) : 0 < geomHorizon T₀ 𝔞 r := by
  unfold geomHorizon; positivity

lemma geomHorizon_anti {T₀ : ℝ} (hT₀ : 0 < T₀) {𝔞 : ℝ} (h𝔞 : 1 ≤ 𝔞) {r R : ℕ} (hr : r ≤ R) :
    geomHorizon T₀ 𝔞 R ≤ geomHorizon T₀ 𝔞 r := by
  unfold geomHorizon
  apply mul_le_mul_of_nonneg_left _ hT₀.le
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have : (r : ℝ) ≤ R := by exact_mod_cast hr
  nlinarith

lemma inv_geomHorizon {T₀ : ℝ} (hT₀ : 0 < T₀) (𝔞 : ℝ) (r : ℕ) :
    1 / geomHorizon T₀ 𝔞 r = ((2 : ℝ) ^ ((1 + 𝔞) / 2)) ^ r / T₀ := by
  unfold geomHorizon
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, Real.rpow_neg (by norm_num)]
  field_simp

lemma sum_pow_le_two_mul {ρ : ℝ} (hρ2 : 2 ≤ ρ) (R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), ρ ^ r ≤ 2 * ρ ^ R := by
  induction R with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h0 : 0 ≤ ρ ^ n := pow_nonneg (by linarith) n
    nlinarith

lemma sum_inv_geomHorizon_le {T₀ : ℝ} (hT₀ : 0 < T₀) {𝔞 : ℝ} (h𝔞 : 1 ≤ 𝔞) (R : ℕ) :
    ∑ r ∈ Finset.range (R + 1), 1 / geomHorizon T₀ 𝔞 r
      ≤ 2 * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) / T₀ := by
  simp_rw [inv_geomHorizon hT₀]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ hT₀.le
  have hρ2 : 2 ≤ (2 : ℝ) ^ ((1 + 𝔞) / 2) := by
    have : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((1 + 𝔞) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    simpa using this
  rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  exact sum_pow_le_two_mul hρ2 R

end MLLangevin.General


open MLLangevin.General MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution :
    ∃ C₁ : ℝ, ∀ {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℕ → ℝ≥0 → Ω → Rd d), (∀ r, EthierKurtz.IsStandardBrownian P (B r)) →
      iIndepFun (fun r ω => fun t => B r t ω) P →
      ∀ (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d)),
      (∃ K, LipschitzWith K b) → (∃ K, LipschitzWith K σ) →
      ∀ (f : Rd d → ℝ), (∃ K, LipschitzWith K f) →
      ∀ (π : Measure (Rd d)) [IsProbabilityMeasure π] (πγ : ℝ → Measure (Rd d))
        (α 𝔞 δ η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₂ c₃ c₄ : ℝ),
      (∀ γ ∈ Set.Ioc (0 : ℝ) η₀, IsProbabilityMeasure (πγ γ)) →
      Integrable f π → (∀ γ ∈ Set.Ioc (0 : ℝ) η₀, Integrable f (πγ γ)) →
      0 < α → α ≤ 1 → 1 ≤ 𝔞 → 𝔞 ≤ 2 → 0 < η₀ → η₀ ≤ 1 / 2 →
      (∀ r, H1 P b σ (B r) f πγ α η₀ c₁) → (∀ r, H2 P b σ (B r) x₀ η₀ 𝔞 c₂) →
      H3 f π πγ η₀ 𝔞 δ c₃ → (∀ r, H4 P b σ (B r) x₀ η₀ c₁ c₄) →
      ∀ (γ₀ r₀ 𝔱 ε τ : ℝ), 0 < γ₀ → γ₀ ≤ η₀ → max 1 (c₃ * γ₀ ^ δ) ≤ r₀ → 0 < 𝔱 →
      t0 𝔞 α c₂ c₄ γ₀ ≤ 𝔱 → 0 < ε → ε < 1 →
      tau1 𝔞 α δ * |Real.log ε| + tau2 𝔞 α δ r₀ c₄ ≤ τ →
      τ ≤ Tsched 𝔞 𝔱 ε (Reps r₀ δ ε) (Reps r₀ δ ε) / 2 →
      eLpNorm (fun ω => estimator b σ x₀ γ₀ (Reps r₀ δ ε) τ (Tsched 𝔞 𝔱 ε (Reps r₀ δ ε)) B f ω
            - ∫ y, f y ∂π) 2 P
          ≤ ENNReal.ofReal (C₁ * lipConst f * ε) ∧
        cost (Reps r₀ δ ε) γ₀ (Tsched 𝔞 𝔱 ε (Reps r₀ δ ε))
          ≤ ca 𝔞 * γ₀⁻¹ * 𝔱 * (if 1 < 𝔞 then ε⁻¹ ^ 2 else ε⁻¹ ^ 2 * (Reps r₀ δ ε : ℝ) ^ 3) := by
  obtain ⟨cu, hcu⟩ := proposition_3_1
  set cu' := |cu| with hcu'
  have hcu0 : 0 ≤ cu' := abs_nonneg cu
  refine ⟨Real.sqrt (2 * cu' + (1 + 3 * cu') ^ 2), ?_⟩
  intro d Ω _ P _ B hB hind b σ hb hσ f hf π _ πγ α 𝔞 δ η₀ x₀ c₁ c₂ c₃ c₄ hπγ hfπ hfπγ hα hα1
    h𝔞1 h𝔞2 hη₀ hη₀2 hH1 hH2 hH3 hH4 γ₀ r₀ 𝔱 ε τ hγ₀ hγη hr₀ h𝔱 ht0 hε hε1 hτ hτT
  set R := Reps r₀ δ ε with hRdef
  obtain ⟨hc3, hDR, hH3'⟩ := hH3
  have hδ : 1 / 2 ≤ δ ∧ δ ≤ 1 := by
    rcases eq_or_lt_of_le h𝔞1 with h | h
    · exact hDR.1 h.symm
    · have := hDR.2 h; constructor <;> linarith
  have hδ0 : 0 < δ := by linarith
  have hr₀1 : 1 ≤ r₀ := le_trans (le_max_left _ _) hr₀
  obtain ⟨hR1, -, -⟩ := Reps_facts hr₀1 hδ0 hε hε1
  set T₀ : ℝ := if 1 < 𝔞 then 𝔱 * ε⁻¹ ^ 2 else 𝔱 * ε⁻¹ ^ 2 * (R : ℝ) ^ 2 with hT₀
  have hR1' : (1 : ℝ) ≤ (R : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ R := by exact_mod_cast hR1
    nlinarith
  have hTlow : 𝔱 * ε⁻¹ ^ 2 ≤ T₀ := by
    rw [hT₀]; split_ifs
    · exact le_rfl
    · have : 0 ≤ 𝔱 * ε⁻¹ ^ 2 := by positivity
      nlinarith
  have hT₀pos : 0 < T₀ := lt_of_lt_of_le (by positivity) hTlow
  have hTs : Tsched 𝔞 𝔱 ε R = geomHorizon T₀ 𝔞 := by
    funext r
    by_cases h : 1 < 𝔞
    · simp only [Tsched, geomHorizon, hT₀, if_pos h]
    · have h1 : 𝔞 = 1 := le_antisymm (not_lt.mp h) h𝔞1
      simp only [Tsched, geomHorizon, hT₀, if_neg h]
      rw [h1]; norm_num
  have hτ0 : 0 ≤ τ := by
    have h1 : 0 ≤ tau1 𝔞 α δ := by
      unfold tau1; apply div_nonneg (by linarith) (by positivity)
    have h2 : 0 ≤ tau2 𝔞 α δ r₀ c₄ := le_max_left _ _
    have := mul_nonneg h1 (abs_nonneg (Real.log ε))
    linarith
  have hαγ : α * γ₀ ≤ 1 := by nlinarith
  rw [hTs] at hτT ⊢
  obtain ⟨herr, hcost⟩ := hcu P B hB hind b σ hb hσ f hf π πγ α 𝔞 δ η₀ x₀ c₁ c₂ c₃ c₄ hπγ hfπ
    hfπγ hα h𝔞1 h𝔞2 hη₀ hη₀2 hH1 hH2 ⟨hc3, hDR, hH3'⟩ hH4 γ₀ R τ T₀ hγ₀ hγη hαγ hR1 hT₀pos
    hτ0 hτT
  constructor
  · -- error bound
    set L := lipConst f with hL
    have hL0 : 0 ≤ L := lipConst_nonneg hf
    set C₁ := Real.sqrt (2 * cu' + (1 + 3 * cu') ^ 2) with hC₁
    have hC0 : 0 ≤ C₁ := Real.sqrt_nonneg _
    have hC2 : C₁ ^ 2 = 2 * cu' + (1 + 3 * cu') ^ 2 := Real.sq_sqrt (by positivity)
    set S := c₄ ^ 2 + max (c₂ ^ 2) (c₂ * c₄) * γ₀ ^ 𝔞 * Real.log γ₀⁻¹ * minTerm 𝔞 R with hS
    set bias := c₃ * levelStep γ₀ R ^ δ + cu * c₁ x₀ / (α * T₀) * Real.exp (-α * τ)
      * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) with hbias
    have hinner : L ^ 2 * (cu / (α * T₀) * S + bias ^ 2) ≤ (C₁ * L * ε) ^ 2 := by
      rcases eq_or_lt_of_le hL0 with hL00 | hLpos
      · rw [← hL00]; simp
      -- c₁ x₀ ∈ [0, c₄]
      have hk0 : 0 ≤ c₁ x₀ := by
        have h0 := hH1 0 x₀ γ₀ ⟨hγ₀, hγη⟩ 0
        simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one] at h0
        have : 0 ≤ c₁ x₀ * L := (abs_nonneg _).trans h0
        exact nonneg_of_mul_nonneg_left this hLpos
      have hkc : c₁ x₀ ≤ c₄ := by
        have h := (hH4 0).2 γ₀ ⟨hγ₀, hγη⟩ 0
        have h' : eLpNorm (fun ω => c₁ (eulerChain b σ γ₀ x₀ (B 0) 0 ω)) 2 P ≤ ENNReal.ofReal c₄ :=
          le_trans le_add_self h
        have he : (fun ω => c₁ (eulerChain b σ γ₀ x₀ (B 0) 0 ω)) = fun _ => c₁ x₀ := rfl
        rw [he, eLpNorm_const' _ (by norm_num) (by norm_num)] at h'
        simp only [measure_univ, ENNReal.one_rpow, mul_one] at h'
        rw [Real.enorm_eq_ofReal_abs] at h'
        have := (ENNReal.ofReal_le_ofReal_iff (hH4 0).1).mp h'
        exact (le_abs_self _).trans this
      have hS0 : 0 ≤ S := by
        rw [hS]
        obtain ⟨hx0, -⟩ := rpow_log_le_one hγ₀ (hγη.trans hη₀2) h𝔞1
        have hmt0 : 0 ≤ minTerm 𝔞 R := by
          unfold minTerm; split_ifs
          · positivity
          · exact le_min (by positivity) (by positivity)
        have hD0 : 0 ≤ max (c₂ ^ 2) (c₂ * c₄) := le_trans (sq_nonneg _) (le_max_left _ _)
        have : 0 ≤ max (c₂ ^ 2) (c₂ * c₄) * (γ₀ ^ 𝔞 * Real.log γ₀⁻¹) * minTerm 𝔞 R := by
          positivity
        nlinarith [sq_nonneg c₄]
      have hαT : 0 < α * T₀ := mul_pos hα hT₀pos
      have ht1 : cu / (α * T₀) * S ≤ 2 * cu' * ε ^ 2 := by
        have h1 : cu / (α * T₀) * S ≤ cu' / (α * T₀) * S :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_abs_self cu) hαT.le) hS0
        exact h1.trans (term1_le R hR1 hcu0 hα h𝔞1 h𝔞2 hγ₀ (hγη.trans hη₀2) h𝔱 ht0 hε hT₀)
      have ht2 : c₃ * levelStep γ₀ R ^ δ ≤ ε := by
        have h := levelStep_rpow_le hγ₀ hr₀1 hδ0 hε hε1
        have hc3γ : c₃ * γ₀ ^ δ ≤ r₀ := le_trans (le_max_right _ _) hr₀
        calc c₃ * levelStep γ₀ R ^ δ ≤ c₃ * (γ₀ ^ δ * ε / r₀) :=
              mul_le_mul_of_nonneg_left h hc3.le
          _ = c₃ * γ₀ ^ δ * ε / r₀ := by ring
          _ ≤ r₀ * ε / r₀ := by
              apply div_le_div_of_nonneg_right _ (by linarith)
              exact mul_le_mul_of_nonneg_right hc3γ hε.le
          _ = ε := by field_simp
      have ht20 : 0 ≤ c₃ * levelStep γ₀ R ^ δ := by
        have := levelStep_pos hγ₀ R
        exact mul_nonneg hc3.le (Real.rpow_nonneg this.le _)
      have hda : da 𝔞 / α * c₄ ^ 2 ≤ 𝔱 := by
        refine le_trans ?_ ht0
        unfold t0
        apply mul_le_mul_of_nonneg_left (le_max_right _ _)
        exact div_nonneg (da_pos h𝔞1).le hα.le
      have ht3 := term3_le (cu := cu') hcu0 hk0 hkc hα h𝔞1 h𝔞2 hδ0 hδ.2 hr₀1 h𝔱 hda hε hε1 hτ
        hTlow
      have hb3 : |cu * c₁ x₀ / (α * T₀) * Real.exp (-α * τ) * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ))|
          ≤ 3 * cu' * ε := by
        refine le_trans (le_of_eq ?_) ht3
        rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_nonneg hk0, abs_of_pos hαT,
          abs_of_pos (Real.exp_pos _), abs_of_pos (Real.rpow_pos_of_pos (by norm_num) _)]
      have hb : |bias| ≤ ε + 3 * cu' * ε := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg ht20]; linarith
      have hbsq : bias ^ 2 ≤ ((1 + 3 * cu') * ε) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      have : cu / (α * T₀) * S + bias ^ 2 ≤ C₁ ^ 2 * ε ^ 2 := by
        have e : ((1 + 3 * cu') * ε) ^ 2 = (1 + 3 * cu') ^ 2 * ε ^ 2 := by ring
        have e2 : (2 * cu' + (1 + 3 * cu') ^ 2) * ε ^ 2 = 2 * cu' * ε ^ 2 + (1 + 3 * cu') ^ 2 * ε ^ 2 := by
          ring
        rw [hC2, e2]; rw [e] at hbsq; linarith
      calc L ^ 2 * (cu / (α * T₀) * S + bias ^ 2) ≤ L ^ 2 * (C₁ ^ 2 * ε ^ 2) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg _)
        _ = (C₁ * L * ε) ^ 2 := by ring
    have hfin : eLpNorm (fun ω => estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f ω
        - ∫ y, f y ∂π) 2 P ^ 2 ≤ ENNReal.ofReal (C₁ * L * ε) ^ 2 := by
      rw [← ENNReal.ofReal_pow (by positivity)]
      refine herr.trans ?_
      exact ENNReal.ofReal_le_ofReal hinner
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).mp hfin
  · -- cost
    refine hcost.trans ?_
    · by_cases h : 1 < 𝔞
      · simp only [if_pos h, hT₀, ca]
        apply le_of_eq; field_simp
      · simp only [if_neg h, hT₀, ca]
        have hR : (1 : ℝ) ≤ R := by exact_mod_cast hR1
        rw [div_le_iff₀ hγ₀]
        have e : 5 / 2 * γ₀⁻¹ * 𝔱 * (ε⁻¹ ^ 2 * (R : ℝ) ^ 3) * γ₀
            = 𝔱 * ε⁻¹ ^ 2 * (R : ℝ) ^ 2 * (5 / 2 * R) := by field_simp
        rw [e]
        apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
