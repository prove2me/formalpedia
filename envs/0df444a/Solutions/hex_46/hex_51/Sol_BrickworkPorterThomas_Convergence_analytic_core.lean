-- Prove2me | solution 1 for BrickworkPorterThomas.Convergence.analytic_core
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:36:32.594578+00:00
-- url     : https://prove2.me/submissions/90dc87a5-85e4-475c-a930-736aadb61cca

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Theorems.hex_c3.hex_ab.Thm_BrickworkPorterThomas_Convergence_char_diff_bound
import Theorems.hex_0c.hex_83.Thm_BrickworkPorterThomas_Convergence_tv_le_fourier_smoothing
open MeasureTheory Set BrickworkPorterThomas.Convergence
namespace BPT_F2A
lemma tvDist_le_one (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    FoundationsRL.DECLower.tvDist μ ν ≤ 1 := by
  unfold FoundationsRL.DECLower.tvDist
  have : Nonempty {s : Set ℝ // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine ciSup_le fun s => ?_
  have h1 := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : μ s.1 ≤ 1)
  have h2 := ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one : ν s.1 ≤ 1)
  simp only [ENNReal.toReal_one] at h1 h2
  rw [abs_le]; constructor <;> linarith [ENNReal.toReal_nonneg (a := μ s.1),
    ENNReal.toReal_nonneg (a := ν s.1)]
lemma tail_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Icc (0:ℝ) 1)ᶜ = 0) (a : ℝ)
    (ha : 0 < a) : (μ {x | a < |x|}).toReal ≤ (∫ x, x ^ 2 ∂μ) / a ^ 2 := by
  have hae : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := mem_ae_iff.mpr hμ
  have hint : Integrable (fun x : ℝ => x ^ 2) μ := by
    refine Integrable.of_bound (by fun_prop) 1 ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x)]
    nlinarith [hx.1, hx.2]
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun x => sq_nonneg x) hint (a ^ 2)
  have hsub : {x : ℝ | a < |x|} ⊆ {x | a ^ 2 ≤ x ^ 2} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have : a ^ 2 ≤ |x| ^ 2 := by nlinarith
    rwa [sq_abs] at this
  have hmono : μ.real {x : ℝ | a < |x|} ≤ μ.real {x | a ^ 2 ≤ x ^ 2} := measureReal_mono hsub
  rw [le_div_iff₀ (by positivity)]
  have e : (μ {x : ℝ | a < |x|}).toReal = μ.real {x | a < |x|} := rfl
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hmono (sq_nonneg a)]
lemma sq_le_two_pow (k : ℕ) : k ^ 2 ≤ 2 * 2 ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n <;> norm_num
    · have : (n+1)^2 ≤ 2 * n^2 := by nlinarith
      calc (n+1)^2 ≤ 2*n^2 := this
        _ ≤ 2*(2*2^n) := by omega
        _ = 2 * 2^(n+1) := by ring
lemma exp_le_inv_sq (c d t : ℝ) (k : ℕ) (hc : 0 < c) (hd : 0 < d) (hlogk : 0 < Real.log k)
    (hcase : 4 * Real.log k ≤ c * k) (ht2 : t ^ 2 ≤ c * d ^ 2 * k / (4 * Real.log k)) :
    Real.exp (-(c * k * d ^ 2 / (d ^ 2 + t ^ 2))) ≤ 1 / (k:ℝ) ^ 2 := by
  have hk : (0:ℝ) < k := by
    by_contra h; push Not at h
    have : (k:ℝ) = 0 := le_antisymm h (Nat.cast_nonneg k)
    rw [this] at hlogk; simp at hlogk
  have hX : 2 * Real.log k ≤ c * k * d ^ 2 / (d ^ 2 + t ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have h3 : 2 * Real.log k * t ^ 2 ≤ c * d ^ 2 * k / 2 := by
      calc 2 * Real.log k * t ^ 2 ≤ 2 * Real.log k * (c * d ^ 2 * k / (4 * Real.log k)) := by
            gcongr
        _ = c * d ^ 2 * k / 2 := by field_simp; ring
    have h4 := mul_le_mul_of_nonneg_right hcase (sq_nonneg d)
    have e : 2 * Real.log k * (d ^ 2 + t ^ 2) = 2 * Real.log k * d ^ 2 + 2 * Real.log k * t ^ 2 := by
      ring
    rw [e]; linarith
  have hexpk : Real.exp (2 * Real.log k) = (k:ℝ) ^ 2 := by
    rw [show 2 * Real.log k = Real.log ((k:ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.exp_log (by positivity)]
  calc Real.exp (-(c * k * d ^ 2 / (d ^ 2 + t ^ 2))) ≤ Real.exp (-(2 * Real.log k)) :=
        Real.exp_le_exp.mpr (neg_le_neg hX)
    _ = 1 / (k:ℝ) ^ 2 := by rw [Real.exp_neg, hexpk, one_div]
lemma M_bound (k : ℕ) (hk : 2 ≤ k) :
    (10 * (1 / (k:ℝ) ^ 2) + 4 * (2:ℝ) ^ (-(k:ℝ))) * k ≤ 18 / k := by
  have hk2 : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  have hpR : (k:ℝ) ^ 2 ≤ 2 * 2 ^ k := by exact_mod_cast sq_le_two_pow k
  have e2 : (2:ℝ) ^ (-(k:ℝ)) = 1 / 2 ^ k := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  have h2k : (0:ℝ) < 2 ^ k := by positivity
  have a1 : 10 * (1 / (k:ℝ) ^ 2) * k = 10 / k := by field_simp
  have a3 : (k:ℝ) / 2 ^ k ≤ 2 / k := by
    rw [div_le_div_iff₀ h2k hkpos]
    have : (k:ℝ) * k = (k:ℝ) ^ 2 := by ring
    linarith
  have a2 : 4 * (1 / (2:ℝ) ^ k) * k = 4 * ((k:ℝ) / 2 ^ k) := by ring
  rw [e2, add_mul, a1, a2]
  have : 10 / (k:ℝ) + 4 * (2 / k) = 18 / k := by ring
  linarith
lemma final_arith (cZ mZ A L k d ε σ W I M T3 T4 TV : ℝ) (hcZ : 0 < cZ) (hmZ : 0 < mZ)
    (hA : 0 < A) (hL : 0 < L) (hk : 2 ≤ k) (hd : 0 < d) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hε2 : ε ^ 2 = Real.log k / k) (hσ : σ = L * ε / d) (hW : W = 2 / (d * ε))
    (hI : I ≤ M * (4 / σ)) (hM0 : 0 ≤ M) (hMk : M * k ≤ 18 / k) (hT3 : T3 ≤ 3 * ε)
    (hT4 : T4 ≤ 3 * ε)
    (hTV : TV ≤ 2 * (A * d) * mZ * σ + cZ * W * I + T3 + T4 + 4 * mZ * σ / W) :
    TV ≤ (2*A*mZ*L + 2*mZ*L + 6 + 144*cZ/(L*(Real.log 2)^2)) * ε := by
  have hkpos : 0 < k := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hk
  have hlogkpos : 0 < Real.log k := lt_of_lt_of_le hlog2 hlogk
  have hσpos : 0 < σ := by rw [hσ]; positivity
  have hWpos : 0 < W := by rw [hW]; positivity
  have hεε : ε ^ 2 ≤ ε := by nlinarith
  have hT1 : 2 * (A * d) * mZ * σ = 2 * A * mZ * L * ε := by rw [hσ]; field_simp
  have hT5 : 4 * mZ * σ / W ≤ 2 * mZ * L * ε := by
    have : 4 * mZ * σ / W = 2 * mZ * L * ε ^ 2 := by rw [hσ, hW]; field_simp; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hεε (by positivity : (0:ℝ) ≤ 2 * mZ * L)
    linarith
  have hWσ : W * (4 / σ) = 8 / (L * ε ^ 2) := by rw [hW, hσ]; field_simp; ring
  have hkey : (Real.log 2) ^ 2 ≤ ε * (k * Real.log k) := by
    have hk1 : Real.log k ≤ ε * k := by
      have : ε ^ 2 * k = Real.log k := by rw [hε2]; field_simp
      have := mul_le_mul_of_nonneg_right hεε hkpos.le
      linarith
    have := mul_le_mul hlogk (hlogk.trans hk1) hlog2.le hlogkpos.le
    calc (Real.log 2) ^ 2 = Real.log 2 * Real.log 2 := by ring
      _ ≤ Real.log k * (ε * k) := this
      _ = ε * (k * Real.log k) := by ring
  have hT2 : cZ * W * I ≤ 144 * cZ / (L * (Real.log 2) ^ 2) * ε := by
    calc cZ * W * I ≤ cZ * W * (M * (4 / σ)) := by gcongr
      _ = cZ * M * (W * (4 / σ)) := by ring
      _ = cZ * M * (8 / (L * ε ^ 2)) := by rw [hWσ]
      _ = 8 * cZ * (M * k) / (L * Real.log k) := by rw [hε2]; field_simp
      _ ≤ 8 * cZ * (18 / k) / (L * Real.log k) := by gcongr
      _ = 144 * cZ / (L * (k * Real.log k)) := by field_simp; ring
      _ ≤ 144 * cZ / (L * (Real.log 2) ^ 2) * ε := by
          rw [div_le_iff₀ (by positivity)]
          have e : 144 * cZ / (L * Real.log 2 ^ 2) * ε * (L * (k * Real.log k)) =
              144 * cZ * (ε * (k * Real.log k)) / Real.log 2 ^ 2 := by field_simp
          rw [e, le_div_iff₀ (by positivity)]
          exact mul_le_mul_of_nonneg_left hkey (by positivity)
  have e : (2*A*mZ*L + 2*mZ*L + 6 + 144*cZ/(L*(Real.log 2)^2)) * ε =
      2 * A * mZ * L * ε + 144 * cZ / (L * (Real.log 2) ^ 2) * ε + 3 * ε + 3 * ε +
        2 * mZ * L * ε := by ring
  rw [e]; linarith
end BPT_F2A
open BPT_F2A in
theorem solution : ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧
    ∀ (μ ν : Measure ℝ) (k : ℕ) (d : ℝ), IsProbabilityMeasure μ → IsProbabilityMeasure ν →
      μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 → ν (Set.Icc (0 : ℝ) 1)ᶜ = 0 → 2 ≤ k → 2 ≤ d →
      (∀ j ≤ k, |∫ x, x ^ j ∂μ - ∫ x, x ^ j ∂ν| ≤ (d ^ k)⁻¹) →
      (∀ j ≤ k, ∫ x, x ^ j ∂ν ≤ (j.factorial : ℝ) / d ^ j) →
      (∀ s : ℝ, FoundationsRL.DECLower.tvDist μ (μ.map (· + s)) ≤ A * d * |s|) →
      (∀ s : ℝ, FoundationsRL.DECLower.tvDist ν (ν.map (· + s)) ≤ A * d * |s|) →
      FoundationsRL.DECLower.tvDist μ ν ≤ C * Real.sqrt (Real.log k / k) := by
  intro A hA
  obtain ⟨c, hc, hchar⟩ := char_diff_bound
  obtain ⟨cZ, mZ, hcZ, hmZ, hfour⟩ := tv_le_fourier_smoothing
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 4 / Real.sqrt c := ⟨_, rfl⟩
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hLpos : 0 < L := by rw [hL]; positivity
  have hL2 : L ^ 2 = 16 / c := by rw [hL, div_pow, Real.sq_sqrt hc.le]; norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 2*A*mZ*L + 2*mZ*L + 6 + 144*cZ/(L*(Real.log 2)^2) :=
    ⟨_, rfl⟩
  have hR : 0 ≤ R := by rw [hRdef]; positivity
  refine ⟨L/2 + R, by positivity, ?_⟩
  intro μ ν k d hμ hν hμs hνs hk hd hmom hmomν hsμ hsν
  have hkR : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0:ℝ) < k := by linarith
  have hlogk : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hkR
  have hlogkpos : 0 < Real.log k := lt_of_lt_of_le hlog2 hlogk
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = Real.sqrt (Real.log k / k) := ⟨_, rfl⟩
  rw [← hε]
  have hε2 : ε ^ 2 = Real.log k / k := by rw [hε]; exact Real.sq_sqrt (by positivity)
  have hεpos : 0 < ε := by rw [hε]; exact Real.sqrt_pos.mpr (by positivity)
  have hε1 : ε ≤ 1 := by
    rw [hε]; apply Real.sqrt_le_one.mpr
    rw [div_le_one hkpos]
    have := Real.log_le_sub_one_of_pos hkpos; linarith
  have hdpos : 0 < d := by linarith
  by_cases hcase : 4 * Real.log k ≤ c * k
  swap
  · push Not at hcase
    have h1 := tvDist_le_one μ ν
    have hc4 : c / 4 < ε ^ 2 := by rw [hε2, lt_div_iff₀ hkpos]; linarith
    have hεc : Real.sqrt c / 2 < ε := by
      have h' : (Real.sqrt c / 2) ^ 2 < ε ^ 2 := by rw [div_pow, Real.sq_sqrt hc.le]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 hεpos.le h'
    have h2 : 1 ≤ L / 2 * ε := by
      rw [hL, show 4 / Real.sqrt c / 2 * ε = (2 * ε) / Real.sqrt c by ring, le_div_iff₀ hsc]
      linarith
    have h3 : 0 ≤ R * ε := by positivity
    calc FoundationsRL.DECLower.tvDist μ ν ≤ 1 := h1
      _ ≤ L / 2 * ε := h2
      _ ≤ (L / 2 + R) * ε := by rw [add_mul]; linarith
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = L * ε / d := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 2 / (d * ε) := ⟨_, rfl⟩
  have hσpos : 0 < σ := by rw [hσ]; positivity
  have hWpos : 0 < W := by rw [hW]; positivity
  have hf := hfour μ ν (A * d) σ W hμ hν hσpos hWpos hsμ hsν
  have hdk : (d ^ k)⁻¹ ≤ (d ^ 2)⁻¹ := by
    apply inv_anti₀ (by positivity)
    exact pow_le_pow_right₀ (by linarith) hk
  have hm2ν : ∫ x, x ^ 2 ∂ν ≤ 2 / d ^ 2 := by
    have := hmomν 2 hk; simpa using this
  have hm2μ : ∫ x, x ^ 2 ∂μ ≤ 3 / d ^ 2 := by
    have h := hmom 2 hk
    have : (d ^ 2)⁻¹ = 1 / d ^ 2 := by ring
    rw [abs_le] at h
    have : 2 / d ^ 2 + 1 / d ^ 2 = 3 / d ^ 2 := by ring
    linarith
  have hW2 : W / 2 = 1 / (d * ε) := by rw [hW]; ring
  have htail : ∀ (ρ : Measure ℝ), IsProbabilityMeasure ρ → ρ (Icc (0:ℝ) 1)ᶜ = 0 →
      ∫ x, x ^ 2 ∂ρ ≤ 3 / d ^ 2 → (ρ {x | W / 2 < |x|}).toReal ≤ 3 * ε := by
    intro ρ hρ hρs hm
    have := tail_le ρ hρs (W / 2) (by positivity)
    refine this.trans ?_
    rw [hW2, div_le_iff₀ (by positivity)]
    have hεε : ε ^ 2 ≤ ε := by nlinarith
    calc ∫ x, x ^ 2 ∂ρ ≤ 3 / d ^ 2 := hm
      _ = 3 * ε ^ 2 * (1 / (d * ε)) ^ 2 := by field_simp
      _ ≤ 3 * ε * (1 / (d * ε)) ^ 2 := by gcongr
  have hT3 := htail μ hμ hμs hm2μ
  have hT4 := htail ν hν hνs (by linarith [show 2 / d ^ 2 ≤ 3 / d ^ 2 by gcongr; norm_num])
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 10 * (1 / (k:ℝ) ^ 2) + 4 * (2:ℝ) ^ (-(k:ℝ)) := ⟨_, rfl⟩
  have h2σ : (2 / σ) ^ 2 = c * d ^ 2 * k / (4 * Real.log k) := by
    have e1 : (2 / σ) ^ 2 = 4 * d ^ 2 / (L ^ 2 * ε ^ 2) := by rw [hσ]; field_simp; ring
    rw [e1, hL2, hε2]; field_simp; ring
  have hpt : ∀ t ∈ Icc (-(2 / σ)) (2 / σ), ‖charFun μ t - charFun ν t‖ ≤ M := by
    intro t ht
    have hb := hchar μ ν k d hμ hν hμs hνs hk hd hmom hmomν t
    have ht2 : t ^ 2 ≤ (2 / σ) ^ 2 := sq_le_sq' ht.1 ht.2
    rw [h2σ] at ht2
    have hE := exp_le_inv_sq c d t k hc hdpos hlogkpos hcase ht2
    refine hb.trans ?_
    rw [hM]; exact add_le_add_left (mul_le_mul_of_nonneg_left hE (by norm_num)) _
  have hInt : ∫ t in Icc (-(2 / σ)) (2 / σ), ‖charFun μ t - charFun ν t‖ ≤ M * (4 / σ) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun t => ‖charFun μ t - charFun ν t‖)
      measure_Icc_lt_top (fun t ht => by rw [norm_norm]; exact hpt t ht)
    have hv : volume.real (Icc (-(2 / σ)) (2 / σ)) = 4 / σ := by
      rw [Real.volume_real_Icc_of_le (by linarith [show 0 < 2 / σ by positivity])]; ring
    rw [hv] at h
    exact (Real.le_norm_self _).trans h
  have hMk : M * k ≤ 18 / k := by rw [hM]; exact M_bound k hk
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hfin := final_arith cZ mZ A L k d ε σ W _ M _ _ _ hcZ hmZ hA hLpos hkR hdpos hεpos hε1
    hε2 hσ hW hInt hM0 hMk hT3 hT4 hf
  rw [← hRdef] at hfin
  have h3 : 0 ≤ L / 2 * ε := by positivity
  calc FoundationsRL.DECLower.tvDist μ ν ≤ R * ε := hfin
    _ ≤ (L / 2 + R) * ε := by rw [add_mul]; linarith
