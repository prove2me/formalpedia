-- Prove2me | solution 1 for MLLangevin.General.bias_estimator_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:42:43.684621+00:00
-- url     : https://prove2.me/submissions/1ecfbb7f-9d4c-4aaa-9f9f-6fa207f54fce

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting


namespace MLLangevin.General

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {d : ℕ}

lemma eulerChain_zero' {Ω : Type*} (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d)) (γ : ℝ)
    (x : Rd d) (W : ℝ≥0 → Ω → Rd d) (ω : Ω) : eulerChain b σ γ x W 0 ω = x := rfl

lemma eulerChain_succ' {Ω : Type*} (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d)) (γ : ℝ)
    (x : Rd d) (W : ℝ≥0 → Ω → Rd d) (n : ℕ) (ω : Ω) :
    eulerChain b σ γ x W (n + 1) ω =
      eulerChain b σ γ x W n ω + γ • b (eulerChain b σ γ x W n ω)
        + σ (eulerChain b σ γ x W n ω)
            (W (Real.toNNReal (((n : ℝ) + 1) * γ)) ω - W (Real.toNNReal ((n : ℝ) * γ)) ω) := rfl

lemma measurable_sigma_apply {Ω : Type*} {m : MeasurableSpace Ω} {σ : Rd d → (Rd d →L[ℝ] Rd d)}
    (hσ : Continuous σ) {X V : Ω → Rd d} (hX : Measurable[m] X) (hV : Measurable[m] V) :
    Measurable[m] (fun ω => σ (X ω) (V ω)) := by
  have hc : Continuous (fun p : Rd d × Rd d => σ p.1 p.2) :=
    (hσ.comp continuous_fst).clm_apply continuous_snd
  exact hc.measurable.comp (hX.prodMk hV)

lemma measurable_eulerChain_of {Ω : Type*} {m : MeasurableSpace Ω} {b : Rd d → Rd d}
    {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ) (γ : ℝ) (x : Rd d)
    (W : ℝ≥0 → Ω → Rd d) (n : ℕ)
    (hW : ∀ i ≤ n, Measurable[m] (W (Real.toNNReal ((i : ℝ) * γ)))) :
    Measurable[m] (eulerChain b σ γ x W n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have ih' := ih (fun i hi => hW i (by omega))
    have h1 : Measurable[m] (W (Real.toNNReal (((n : ℝ) + 1) * γ))) := by
      have := hW (n + 1) le_rfl
      simpa using this
    have h2 := hW n (by omega)
    have : eulerChain b σ γ x W (n + 1) = fun ω =>
      eulerChain b σ γ x W n ω + γ • b (eulerChain b σ γ x W n ω)
        + σ (eulerChain b σ γ x W n ω)
            (W (Real.toNNReal (((n : ℝ) + 1) * γ)) ω - W (Real.toNNReal ((n : ℝ) * γ)) ω) := rfl
    rw [this]
    exact (ih'.add ((hb.measurable.comp ih').const_smul γ)).add
      (measurable_sigma_apply hσ ih' (h1.sub h2))

/-- The canonical driver on path space. -/
def pathW (d : ℕ) : ℝ≥0 → (ℝ≥0 → Rd d) → Rd d := fun t w => w t

lemma measurable_eulerChain_path {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)}
    (hb : Continuous b) (hσ : Continuous σ) (γ : ℝ) (n : ℕ) :
    Measurable (fun p : Rd d × (ℝ≥0 → Rd d) => eulerChain b σ γ p.1 (pathW d) n p.2) := by
  induction n with
  | zero => exact measurable_fst
  | succ n ih =>
    have hev : ∀ t, Measurable (fun p : Rd d × (ℝ≥0 → Rd d) => p.2 t) :=
      fun t => (measurable_pi_apply t).comp measurable_snd
    have : (fun p : Rd d × (ℝ≥0 → Rd d) => eulerChain b σ γ p.1 (pathW d) (n + 1) p.2) =
      fun p => eulerChain b σ γ p.1 (pathW d) n p.2 + γ • b (eulerChain b σ γ p.1 (pathW d) n p.2)
        + σ (eulerChain b σ γ p.1 (pathW d) n p.2)
            (p.2 (Real.toNNReal (((n : ℝ) + 1) * γ)) - p.2 (Real.toNNReal ((n : ℝ) * γ))) := rfl
    rw [this]
    exact (ih.add ((hb.measurable.comp ih).const_smul γ)).add
      (measurable_sigma_apply hσ ih ((hev _).sub (hev _)))

lemma eulerChain_eq_path {Ω : Type*} (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d)) (γ : ℝ)
    (x : Rd d) (W : ℝ≥0 → Ω → Rd d) (n : ℕ) (ω : Ω) :
    eulerChain b σ γ x W n ω = eulerChain b σ γ x (pathW d) n (fun t => W t ω) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [eulerChain_succ', eulerChain_succ', ih]; rfl

/-- Shift identity (Markov structure of the scheme). -/
lemma eulerChain_add {Ω : Type*} (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d)) {γ : ℝ}
    (hγ : 0 ≤ γ) (x : Rd d) (W : ℝ≥0 → Ω → Rd d) (k m : ℕ) (ω : Ω) :
    eulerChain b σ γ x W (k + m) ω =
      eulerChain b σ γ (eulerChain b σ γ x W k ω)
        (fun t ω => W (Real.toNNReal ((k : ℝ) * γ) + t) ω - W (Real.toNNReal ((k : ℝ) * γ)) ω)
        m ω := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc, eulerChain_succ', eulerChain_succ', ih]
    have hk : 0 ≤ (k : ℝ) * γ := mul_nonneg (Nat.cast_nonneg _) hγ
    have e1 : Real.toNNReal ((k : ℝ) * γ) + Real.toNNReal (((m : ℝ) + 1) * γ)
        = Real.toNNReal ((((k + m : ℕ) : ℝ) + 1) * γ) := by
      rw [← Real.toNNReal_add hk (by positivity)]; congr 1; push_cast; ring
    have e2 : Real.toNNReal ((k : ℝ) * γ) + Real.toNNReal ((m : ℝ) * γ)
        = Real.toNNReal (((k + m : ℕ) : ℝ) * γ) := by
      rw [← Real.toNNReal_add hk (by positivity)]; congr 1; push_cast; ring
    rw [e1, e2]
    congr 2
    abel

set_option warn.classDefReducibility false in
/-- the past sigma-algebra at time `t₀` -/
def pastSigma {Ω : Type*} (W : ℝ≥0 → Ω → Rd d) (t₀ : ℝ≥0) : MeasurableSpace Ω :=
  MeasurableSpace.comap (fun ω (t : Set.Iic t₀) => W t ω) inferInstance

lemma pastSigma_le {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → Rd d}
    (hW : ∀ t, Measurable (W t)) (t₀ : ℝ≥0) : pastSigma W t₀ ≤ ‹MeasurableSpace Ω› :=
  (measurable_pi_lambda (fun ω (t : Set.Iic t₀) => W t ω) (fun t => hW t)).comap_le

lemma measurable_past_eval {Ω : Type*} (W : ℝ≥0 → Ω → Rd d) {t₀ t : ℝ≥0} (ht : t ≤ t₀) :
    Measurable[pastSigma W t₀] (W t) := by
  have h1 : Measurable[pastSigma W t₀] (fun ω (t : Set.Iic t₀) => W t ω) :=
    Measurable.of_comap_le le_rfl
  exact (measurable_pi_apply (⟨t, ht⟩ : Set.Iic t₀)).comp h1

lemma measurable_eulerChain_past {Ω : Type*} {b : Rd d → Rd d}
    {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ) {γ : ℝ}
    (hγ : 0 ≤ γ) (x : Rd d) (W : ℝ≥0 → Ω → Rd d) (n : ℕ) {t₀ : ℝ≥0}
    (ht : Real.toNNReal ((n : ℝ) * γ) ≤ t₀) :
    Measurable[pastSigma W t₀] (eulerChain b σ γ x W n) := by
  apply measurable_eulerChain_of hb hσ
  intro i hi
  apply measurable_past_eval
  refine le_trans (Real.toNNReal_le_toNNReal ?_) ht
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hγ

end MLLangevin.General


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

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]

lemma lpNorm_le_of_le_mul {P : Measure Ω} {u : Ω → ℝ} {v : Ω → Rd d} {K : ℝ} (hK : 0 ≤ K)
    (hv : MemLp v 2 P) (h : ∀ ω, |u ω| ≤ K * ‖v ω‖) : lpNorm u 2 P ≤ K * lpNorm v 2 P := by
  have hg : MemLp (fun ω => K * ‖v ω‖) 2 P := hv.norm.const_mul K
  refine (lpNorm_mono_real hg (fun ω => by simpa [Real.norm_eq_abs] using h ω)).trans (le_of_eq ?_)
  have : (fun ω => K * ‖v ω‖) = K • (fun ω => ‖v ω‖) := rfl
  rw [this, lpNorm_const_smul, lpNorm_norm hv.1]
  simp [abs_of_nonneg hK]

lemma memLp_of_eLpNorm_le {P : Measure Ω} {E : Type*} [NormedAddCommGroup E] {u : Ω → E}
    (hu : AEStronglyMeasurable u P) {c : ℝ} (h : eLpNorm u 2 P ≤ ENNReal.ofReal c) :
    MemLp u 2 P ∧ lpNorm u 2 P ≤ max c 0 := by
  have hm : MemLp u 2 P := ⟨hu, h.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hm, ?_⟩
  rw [← toReal_eLpNorm hu]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal'] at this
  exact this

/-- Consequences of (H₄) at one step and one index. -/
lemma H4_consequences {P : Measure Ω} {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)}
    {W : ℝ≥0 → Ω → Rd d} {x₀ : Rd d} {η₀ : ℝ} {c₁ : Rd d → ℝ} {c₄ : ℝ}
    (hH4 : H4 P b σ W x₀ η₀ c₁ c₄) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (n : ℕ)
    (hX : Measurable (eulerChain b σ γ x₀ W n)) :
    MemLp (fun ω => eulerChain b σ γ x₀ W n ω - x₀) 2 P ∧
      lpNorm (fun ω => eulerChain b σ γ x₀ W n ω - x₀) 2 P ≤ c₄ ∧
      eLpNorm (fun ω => c₁ (eulerChain b σ γ x₀ W n ω)) 2 P ≤ ENNReal.ofReal c₄ := by
  obtain ⟨hc₄, h⟩ := hH4
  have h1 := h γ hγ n
  have h2 : eLpNorm (fun ω => eulerChain b σ γ x₀ W n ω - x₀) 2 P ≤ ENNReal.ofReal c₄ :=
    le_trans le_self_add h1
  have h3 : eLpNorm (fun ω => c₁ (eulerChain b σ γ x₀ W n ω)) 2 P ≤ ENNReal.ofReal c₄ :=
    le_trans le_add_self h1
  obtain ⟨hm, hl⟩ := memLp_of_eLpNorm_le (hX.sub measurable_const).aestronglyMeasurable h2
  exact ⟨hm, hl.trans (by simp [hc₄]), h3⟩

/-- `f(X̄_n) ∈ L²` with `‖f(X̄_n) − f(x₀)‖₂ ≤ [f]₁ c₄` under (H₄). -/
lemma memLp_f_chain {P : Measure Ω} [IsFiniteMeasure P] {W : ℝ≥0 → Ω → Rd d} (hWm : ∀ t, Measurable (W t))
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ)
    {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) {x₀ : Rd d} {η₀ : ℝ} {c₁ : Rd d → ℝ} {c₄ : ℝ}
    (hH4 : H4 P b σ W x₀ η₀ c₁ c₄) {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (n : ℕ) :
    MemLp (fun ω => f (eulerChain b σ γ x₀ W n ω)) 2 P ∧
      lpNorm (fun ω => f (eulerChain b σ γ x₀ W n ω) - f x₀) 2 P ≤ lipConst f * c₄ := by
  have hfc : Continuous f := lipConst_continuous hf
  have hL := lipConst_nonneg hf
  have hXm : Measurable (eulerChain b σ γ x₀ W n) :=
    measurable_eulerChain_of hb hσ γ x₀ W n (fun i _ => hWm _)
  obtain ⟨hmX, hlX, -⟩ := H4_consequences hH4 hγ n hXm
  have hb' : ∀ ω, |f (eulerChain b σ γ x₀ W n ω) - f x₀|
      ≤ lipConst f * ‖eulerChain b σ γ x₀ W n ω - x₀‖ := fun ω => abs_sub_le_lipConst hf _ _
  have h1 : MemLp (fun ω => f (eulerChain b σ γ x₀ W n ω) - f x₀) 2 P := by
    refine MemLp.of_le (hmX.norm.const_mul (lipConst f)) ?_ ?_
    · exact ((hfc.measurable.comp hXm).sub measurable_const).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun ω => by
        simpa [Real.norm_eq_abs, abs_of_nonneg hL] using hb' ω)
  refine ⟨?_, (lpNorm_le_of_le_mul hL hmX hb').trans (mul_le_mul_of_nonneg_left hlX hL)⟩
  have := h1.add (memLp_const (f x₀))
  convert this using 1
  funext ω; simp

end MLLangevin.General


namespace MLLangevin.General

open MeasureTheory

/-- clamp points of the grid inside `[τ, T]` -/
noncomputable def gridPt (γ τ T : ℝ) (k : ℕ) : ℝ := max τ (min T ((k : ℝ) * γ))

lemma gridPt_mono (γ τ T : ℝ) (hγ : 0 ≤ γ) (k : ℕ) : gridPt γ τ T k ≤ gridPt γ τ T (k + 1) := by
  unfold gridPt
  apply max_le_max le_rfl (min_le_min le_rfl _)
  push_cast; nlinarith

lemma gridPt_zero (γ τ T : ℝ) (hτ : 0 ≤ τ) : gridPt γ τ T 0 = τ := by
  unfold gridPt; simp only [Nat.cast_zero, zero_mul]
  exact max_eq_left ((min_le_right _ _).trans hτ)

lemma gridPt_of_le (γ τ T : ℝ) (hτT : τ ≤ T) (k : ℕ) (hk : T ≤ (k : ℝ) * γ) :
    gridPt γ τ T k = T := by
  unfold gridPt; rw [min_eq_left hk, max_eq_right hτT]

lemma floor_eq_on_cell {γ τ T : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (k : ℕ) :
    Set.EqOn (fun s => ⌊s / γ⌋₊) (fun _ => k) (Set.uIoo (gridPt γ τ T k) (gridPt γ τ T (k + 1))) := by
  intro s hs
  rw [Set.uIoo, min_eq_left (gridPt_mono γ τ T hγ.le k),
    max_eq_right (gridPt_mono γ τ T hγ.le k)] at hs
  obtain ⟨h1, h2⟩ := hs
  simp only
  unfold gridPt at h1 h2
  -- s > kγ and s < (k+1)γ
  have hlo : (k : ℝ) * γ ≤ s := by
    by_contra hcon
    push Not at hcon
    -- then min T (kγ) ... s < kγ; need contradiction
    have hs1 : max τ (min T ((k : ℝ) * γ)) < s := h1
    have hTs : T < s ∨ (k : ℝ) * γ ≤ s := by
      rcases le_total T ((k : ℝ) * γ) with h | h
      · rw [min_eq_left h] at hs1; exact Or.inl (lt_of_le_of_lt (le_max_right _ _) hs1)
      · rw [min_eq_right h] at hs1; exact Or.inr (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hs1))
    rcases hTs with h | h
    · have : s < max τ (min T (((k + 1 : ℕ) : ℝ) * γ)) := h2
      have : max τ (min T (((k + 1 : ℕ) : ℝ) * γ)) ≤ T := max_le hτT (min_le_left _ _)
      linarith
    · linarith
  have hhi : s < ((k : ℝ) + 1) * γ := by
    have hs2 : s < max τ (min T (((k + 1 : ℕ) : ℝ) * γ)) := h2
    push_cast at hs2
    rcases le_total τ (min T (((k : ℝ) + 1) * γ)) with h | h
    · rw [max_eq_right h] at hs2; exact lt_of_lt_of_le hs2 (min_le_right _ _)
    · rw [max_eq_left h] at hs2
      have : τ ≤ max τ (min T ((k : ℝ) * γ)) := le_max_left _ _
      linarith
  have hs0 : 0 ≤ s / γ := div_nonneg ((by positivity : (0:ℝ) ≤ (k:ℝ) * γ).trans hlo) hγ.le
  rw [Nat.floor_eq_iff hs0]
  constructor
  · rw [le_div_iff₀ hγ]; exact hlo
  · rw [div_lt_iff₀ hγ]; exact hhi

/-- The occupation integral of a grid-indexed function is a weighted finite sum. -/
theorem intervalIntegral_floor_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → E) {γ τ T : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (N : ℕ)
    (hN : T ≤ (N : ℝ) * γ) :
    ∫ s in τ..T, F ⌊s / γ⌋₊ =
      ∑ k ∈ Finset.range N, (gridPt γ τ T (k + 1) - gridPt γ τ T k) • F k := by
  have hcell : ∀ k, ∫ s in gridPt γ τ T k..gridPt γ τ T (k + 1), F ⌊s / γ⌋₊
      = (gridPt γ τ T (k + 1) - gridPt γ τ T k) • F k := by
    intro k
    rw [intervalIntegral.integral_congr_uIoo (g := fun _ => F k)
      (fun s hs => by
        have := floor_eq_on_cell hγ hτ hτT k hs; simp only at this; simp only [this])]
    exact intervalIntegral.integral_const _
  have hint : ∀ k < N, IntervalIntegrable (fun s => F ⌊s / γ⌋₊) volume
      (gridPt γ τ T k) (gridPt γ τ T (k + 1)) := by
    intro k _
    refine (intervalIntegrable_const (c := F k)).congr_uIoo ?_
    intro s hs
    have := floor_eq_on_cell hγ hτ hτT k hs; simp only at this; simp only [this]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [gridPt_zero γ τ T hτ, gridPt_of_le γ τ T hτT N hN] at hsum
  rw [← hsum]
  exact Finset.sum_congr rfl (fun k _ => hcell k)

lemma intervalIntegrable_floor {E : Type*} [NormedAddCommGroup E]
    (F : ℕ → E) {γ τ T : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hτT : τ ≤ T) :
    IntervalIntegrable (fun s => F ⌊s / γ⌋₊) volume τ T := by
  set N := ⌈T / γ⌉₊
  have hN : T ≤ (N : ℝ) * γ := by
    have := Nat.le_ceil (T / γ)
    rw [div_le_iff₀ hγ] at this; exact this
  have h := IntervalIntegrable.trans_iterate (a := gridPt γ τ T) (n := N)
    (f := fun s => F ⌊s / γ⌋₊) (μ := volume) (fun k _ => by
      refine (intervalIntegrable_const (c := F k)).congr_uIoo ?_
      intro s hs
      have := floor_eq_on_cell hγ hτ hτT k hs; simp only at this; simp only [this])
  rwa [gridPt_zero γ τ T hτ, gridPt_of_le γ τ T hτT N hN] at h

end MLLangevin.General


namespace MLLangevin.General

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {d : ℕ}

lemma integral_exp_neg_le' (α τ T : ℝ) (hα : 0 < α) :
    ∫ s in τ..T, Real.exp (-α * s) ≤ Real.exp (-α * τ) / α := by
  have hderiv : ∀ x ∈ Set.uIcc τ T,
      HasDerivAt (fun s => -Real.exp (-α * s) / α) (Real.exp (-α * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun s => -α * s) (-α) x := by
      simpa using (hasDerivAt_id x).const_mul (-α)
    have h2 : HasDerivAt (fun s => -Real.exp (-α * s) / α) (-(Real.exp (-α * x) * -α) / α) x :=
      (h1.exp.neg).div_const α
    exact h2.congr_deriv (by field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have : 0 ≤ Real.exp (-α * T) / α := div_nonneg (Real.exp_pos _).le hα.le
  have e : -Real.exp (-α * T) / α - -Real.exp (-α * τ) / α
      = Real.exp (-α * τ) / α - Real.exp (-α * T) / α := by ring
  linarith

/-- Lemma 3.1 with `τ ≥ 0` (any `τ ≤ T/2`). -/
theorem lemma_3_1_gen {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : ℝ≥0 → Ω → Rd d) (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (f : Rd d → ℝ) (πγ : ℝ → Measure (Rd d))
    (α η₀ : ℝ) (c₁ : Rd d → ℝ) (hα : 0 < α) (hH1 : H1 P b σ W f πγ α η₀ c₁)
    (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (m : ℕ) (hm : 0 < m)
    (τ T : ℝ) (hT : 0 < T) (hτT : τ ≤ T / 2) (x : Rd d) :
    |(T - τ)⁻¹ * ∫ s in τ..T,
        (∫ ω, f (eulerChain b σ γ x W (m * ⌊s / ((m : ℝ) * γ)⌋₊) ω) ∂P - ∫ y, f y ∂(πγ γ))|
      ≤ 2 * Real.exp (α * ((m : ℝ) * γ)) * c₁ x * lipConst f * Real.exp (-α * τ) / (α * T) := by
  set η : ℝ := (m : ℝ) * γ with hη
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hηpos : 0 < η := mul_pos hm0 hγ.1
  set K : ℝ := c₁ x * lipConst f with hK
  set g : ℝ → ℝ := fun s =>
    ∫ ω, f (eulerChain b σ γ x W (m * ⌊s / η⌋₊) ω) ∂P - ∫ y, f y ∂(πγ γ) with hg
  have hbound : ∀ s, |g s| ≤ K * Real.exp (-α * (η * ⌊s / η⌋₊)) := by
    intro s
    have := hH1 x γ hγ (m * ⌊s / η⌋₊)
    simp only [hg, hK]
    convert this using 3
    push_cast; ring
  have hK0 : 0 ≤ K := by
    have h := hbound 0
    have h' : 0 ≤ K * Real.exp (-α * (η * ⌊(0:ℝ) / η⌋₊)) := (abs_nonneg _).trans h
    exact nonneg_of_mul_nonneg_left h' (Real.exp_pos _)
  have hbound2 : ∀ s, |g s| ≤ K * Real.exp (α * η) * Real.exp (-α * s) := by
    intro s
    refine (hbound s).trans ?_
    have e : K * Real.exp (α * η) * Real.exp (-α * s) = K * Real.exp (α * η + -α * s) := by
      rw [Real.exp_add]; ring
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hK0
    apply Real.exp_le_exp.mpr
    have h1 : s / η < ⌊s / η⌋₊ + 1 := Nat.lt_floor_add_one _
    have h2 : s < η * ⌊s / η⌋₊ + η := by
      have := mul_lt_mul_of_pos_left h1 hηpos
      rw [mul_div_cancel₀ _ hηpos.ne'] at this
      linarith
    nlinarith
  have hτT' : τ ≤ T := by linarith
  have hint : |∫ s in τ..T, g s| ≤ K * Real.exp (α * η) * (Real.exp (-α * τ) / α) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le (μ := MeasureTheory.volume) (f := g)
      (g := fun s => K * Real.exp (α * η) * Real.exp (-α * s)) hτT'
      (Filter.Eventually.of_forall (fun s _ => by simpa [Real.norm_eq_abs] using hbound2 s))
      (by apply Continuous.intervalIntegrable; fun_prop)
    rw [Real.norm_eq_abs] at h
    refine h.trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_exp_neg_le' α τ T hα)
      (mul_nonneg hK0 (Real.exp_pos _).le)
  have hTτ : 0 < T - τ := by linarith
  have hinv : (T - τ)⁻¹ ≤ 2 / T := by
    rw [inv_eq_one_div, div_le_div_iff₀ hTτ hT]; linarith
  rw [abs_mul, abs_of_pos (inv_pos.mpr hTτ)]
  calc (T - τ)⁻¹ * |∫ s in τ..T, g s|
      ≤ (2 / T) * (K * Real.exp (α * η) * (Real.exp (-α * τ) / α)) :=
        mul_le_mul hinv hint (abs_nonneg _) (by positivity)
    _ = 2 * Real.exp (α * η) * K * Real.exp (-α * τ) / (α * T) := by
        field_simp
    _ = _ := by simp only [hK]; ring

/-- Interchange of expectation and occupation integral (finite sums). -/
lemma integral_occupation {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (Z : ℕ → Ω → ℝ)
    (hZ : ∀ k, Integrable (Z k) P) {γ τ T : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hτT : τ ≤ T) :
    Integrable (fun ω => ∫ s in τ..T, Z ⌊s / γ⌋₊ ω) P ∧
      ∫ ω, (∫ s in τ..T, Z ⌊s / γ⌋₊ ω) ∂P = ∫ s in τ..T, (∫ ω, Z ⌊s / γ⌋₊ ω ∂P) := by
  set N := ⌈T / γ⌉₊
  have hN : T ≤ (N : ℝ) * γ := by
    have := Nat.le_ceil (T / γ)
    rw [div_le_iff₀ hγ] at this; exact this
  have hrep : ∀ ω, ∫ s in τ..T, Z ⌊s / γ⌋₊ ω
      = ∑ k ∈ Finset.range N, (gridPt γ τ T (k + 1) - gridPt γ τ T k) * Z k ω := by
    intro ω
    rw [intervalIntegral_floor_eq_sum (fun k => Z k ω) hγ hτ hτT N hN]
    simp [smul_eq_mul]
  simp_rw [hrep]
  have hi : ∀ k ∈ Finset.range N,
      Integrable (fun ω => (gridPt γ τ T (k + 1) - gridPt γ τ T k) * Z k ω) P :=
    fun k _ => (hZ k).const_mul _
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi,
    intervalIntegral_floor_eq_sum (fun k => ∫ ω, Z k ω ∂P) hγ hτ hτT N hN]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_const_mul, smul_eq_mul]

/-- expectation of one occupation average along one scheme -/
lemma expect_occ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → Rd d} (hWm : ∀ t, Measurable (W t))
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ)
    {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) {x₀ : Rd d} {η₀ : ℝ} {c₁ : Rd d → ℝ}
    {c₄ : ℝ} (hH4 : H4 P b σ W x₀ η₀ c₁ c₄) (πγ : ℝ → Measure (Rd d))
    {h : ℝ} (hh : h ∈ Set.Ioc (0 : ℝ) η₀) (m : ℕ) (hm : 0 < m) {τ T : ℝ} (hτ : 0 ≤ τ)
    (hτT : τ < T) :
    Integrable (fun ω => ∫ s in τ..T, f (eulerChain b σ h x₀ W (m * ⌊s / ((m : ℝ) * h)⌋₊) ω)) P ∧
    (T - τ)⁻¹ * ∫ ω, (∫ s in τ..T, f (eulerChain b σ h x₀ W (m * ⌊s / ((m : ℝ) * h)⌋₊) ω)) ∂P
      = (T - τ)⁻¹ * (∫ s in τ..T,
          (∫ ω, f (eulerChain b σ h x₀ W (m * ⌊s / ((m : ℝ) * h)⌋₊) ω) ∂P - ∫ y, f y ∂(πγ h)))
        + ∫ y, f y ∂(πγ h) := by
  set Z : ℕ → Ω → ℝ := fun k ω => f (eulerChain b σ h x₀ W (m * k) ω) with hZ
  have hZi : ∀ k, Integrable (Z k) P := fun k =>
    ((memLp_f_chain hWm hb hσ hf hH4 hh (m * k)).1).integrable one_le_two
  have hmh : 0 < (m : ℝ) * h := mul_pos (by exact_mod_cast hm) hh.1
  obtain ⟨hi, he⟩ := integral_occupation Z hZi hmh hτ hτT.le
  refine ⟨hi, ?_⟩
  have he' : ∫ ω, (∫ s in τ..T, f (eulerChain b σ h x₀ W (m * ⌊s / ((m : ℝ) * h)⌋₊) ω)) ∂P
      = ∫ s in τ..T, (∫ ω, f (eulerChain b σ h x₀ W (m * ⌊s / ((m : ℝ) * h)⌋₊) ω) ∂P) := he
  have hA : IntervalIntegrable
      (fun s => ∫ ω, f (eulerChain b σ h x₀ W (m * ⌊s / ((m : ℝ) * h)⌋₊) ω) ∂P) volume τ T :=
    intervalIntegrable_floor (fun k => ∫ ω, Z k ω ∂P) hmh hτ hτT.le
  rw [he', intervalIntegral.integral_sub hA intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  have hTτ : T - τ ≠ 0 := by linarith
  field_simp
  ring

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

lemma level_zero_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℕ → ℝ≥0 → Ω → Rd d} (hWm : ∀ t, Measurable (B 0 t))
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ)
    {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) {x₀ : Rd d} {α η₀ : ℝ} {c₁ : Rd d → ℝ}
    {c₄ : ℝ} (hα : 0 < α) (πγ : ℝ → Measure (Rd d)) (hH1 : H1 P b σ (B 0) f πγ α η₀ c₁)
    (hH4 : H4 P b σ (B 0) x₀ η₀ c₁ c₄)
    {γ₀ : ℝ} (hγ₀ : γ₀ ∈ Set.Ioc (0 : ℝ) η₀) {τ : ℝ} (hτ : 0 ≤ τ) (T : ℕ → ℝ) (hT : 0 < T 0)
    (hτT : τ ≤ T 0 / 2) :
    Integrable (levelTerm b σ x₀ γ₀ τ T B f 0) P ∧
    |∫ ω, levelTerm b σ x₀ γ₀ τ T B f 0 ω ∂P - ∫ y, f y ∂(πγ γ₀)|
      ≤ 2 * Real.exp (α * γ₀) * c₁ x₀ * lipConst f * Real.exp (-α * τ) / (α * T 0) := by
  obtain ⟨hi, he⟩ := expect_occ hWm hb hσ hf hH4 πγ hγ₀ 1 one_pos hτ (by linarith : τ < T 0)
  have hb3 := lemma_3_1_gen P (B 0) b σ f πγ α η₀ c₁ hα hH1 γ₀ hγ₀ 1 one_pos τ (T 0) hT hτT x₀
  simp only [Nat.cast_one, one_mul] at hi he hb3
  have hlt : levelTerm b σ x₀ γ₀ τ T B f 0
      = fun ω => (T 0 - τ)⁻¹ * ∫ s in τ..T 0, f (eulerChain b σ γ₀ x₀ (B 0) ⌊s / γ₀⌋₊ ω) := rfl
  rw [hlt]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, he]
  simpa using hb3

lemma level_succ_bias {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℕ → ℝ≥0 → Ω → Rd d} (r : ℕ) (hWm : ∀ t, Measurable (B (r + 1) t))
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ)
    {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) {x₀ : Rd d} {α η₀ : ℝ} {c₁ : Rd d → ℝ}
    {c₄ : ℝ} (hα : 0 < α) (πγ : ℝ → Measure (Rd d)) (hH1 : H1 P b σ (B (r + 1)) f πγ α η₀ c₁)
    (hH4 : H4 P b σ (B (r + 1)) x₀ η₀ c₁ c₄)
    {γ₀ : ℝ} (hγ : levelStep γ₀ r ∈ Set.Ioc (0 : ℝ) η₀) {τ : ℝ} (hτ : 0 ≤ τ) (T : ℕ → ℝ)
    (hT : 0 < T (r + 1)) (hτT : τ ≤ T (r + 1) / 2) :
    Integrable (levelTerm b σ x₀ γ₀ τ T B f (r + 1)) P ∧
    |∫ ω, levelTerm b σ x₀ γ₀ τ T B f (r + 1) ω ∂P
        - (∫ y, f y ∂(πγ (levelStep γ₀ (r + 1))) - ∫ y, f y ∂(πγ (levelStep γ₀ r)))|
      ≤ 4 * Real.exp (α * levelStep γ₀ r) * c₁ x₀ * lipConst f * Real.exp (-α * τ)
          / (α * T (r + 1)) := by
  rw [← levelStep_succ]
  set γ := levelStep γ₀ r with hγdef
  have hγ2 : γ / 2 ∈ Set.Ioc (0 : ℝ) η₀ := ⟨by linarith [hγ.1], by linarith [hγ.1, hγ.2]⟩
  have hτlt : τ < T (r + 1) := by linarith
  obtain ⟨hi1, he1⟩ := expect_occ hWm hb hσ hf hH4 πγ hγ2 2 two_pos hτ hτlt
  obtain ⟨hi2, he2⟩ := expect_occ hWm hb hσ hf hH4 πγ hγ 1 one_pos hτ hτlt
  have hb1 := lemma_3_1_gen P (B (r + 1)) b σ f πγ α η₀ c₁ hα hH1 (γ / 2) hγ2 2 two_pos τ
    (T (r + 1)) hT hτT x₀
  have hb2 := lemma_3_1_gen P (B (r + 1)) b σ f πγ α η₀ c₁ hα hH1 γ hγ 1 one_pos τ
    (T (r + 1)) hT hτT x₀
  have h2 : ((2 : ℕ) : ℝ) * (γ / 2) = γ := by push_cast; ring
  rw [h2] at hi1 he1 hb1
  simp only [Nat.cast_one, one_mul] at hi2 he2 hb2
  have hlt : levelTerm b σ x₀ γ₀ τ T B f (r + 1)
      = fun ω => (T (r + 1) - τ)⁻¹ *
          (∫ s in τ..T (r + 1), f (eulerChain b σ (γ / 2) x₀ (B (r + 1)) (2 * ⌊s / γ⌋₊) ω))
        - (T (r + 1) - τ)⁻¹ *
          (∫ s in τ..T (r + 1), f (eulerChain b σ γ x₀ (B (r + 1)) ⌊s / γ⌋₊ ω)) := by
    funext ω
    show (T (r + 1) - τ)⁻¹ * ∫ s in τ..T (r + 1), Gproc b σ f γ x₀ (B (r + 1)) s ω = _
    unfold Gproc
    rw [intervalIntegral.integral_sub
      (intervalIntegrable_floor (fun k => f (eulerChain b σ (γ / 2) x₀ (B (r + 1)) (2 * k) ω))
        hγ.1 hτ hτlt.le)
      (intervalIntegrable_floor (fun k => f (eulerChain b σ γ x₀ (B (r + 1)) k ω))
        hγ.1 hτ hτlt.le)]
    ring
  rw [hlt]
  refine ⟨(hi1.const_mul _).sub (hi2.const_mul _), ?_⟩
  rw [integral_sub (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul,
    he1, he2]
  set A1 := (T (r + 1) - τ)⁻¹ * (∫ s in τ..T (r + 1),
      (∫ ω, f (eulerChain b σ (γ / 2) x₀ (B (r + 1)) (2 * ⌊s / γ⌋₊) ω) ∂P
        - ∫ y, f y ∂(πγ (γ / 2))))
  set A2 := (T (r + 1) - τ)⁻¹ * (∫ s in τ..T (r + 1),
      (∫ ω, f (eulerChain b σ γ x₀ (B (r + 1)) ⌊s / γ⌋₊ ω) ∂P - ∫ y, f y ∂(πγ γ)))
  have e : A1 + ∫ y, f y ∂(πγ (γ / 2)) - (A2 + ∫ y, f y ∂(πγ γ))
      - (∫ y, f y ∂(πγ (γ / 2)) - ∫ y, f y ∂(πγ γ)) = A1 - A2 := by ring
  rw [e]
  calc |A1 - A2| ≤ |A1| + |A2| := abs_sub _ _
    _ ≤ _ := by
      have : 4 * Real.exp (α * γ) * c₁ x₀ * lipConst f * Real.exp (-α * τ) / (α * T (r + 1))
          = 2 * Real.exp (α * γ) * c₁ x₀ * lipConst f * Real.exp (-α * τ) / (α * T (r + 1))
            + 2 * Real.exp (α * γ) * c₁ x₀ * lipConst f * Real.exp (-α * τ) / (α * T (r + 1)) := by
        ring
      rw [this]
      exact add_le_add hb1 hb2

/-- Bias of the multilevel estimator (Proposition 3.2 with `τ ≥ 0`). -/
theorem bias_estimator_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℕ → ℝ≥0 → Ω → Rd d)
    (hB : ∀ r, EthierKurtz.IsStandardBrownian P (B r))
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f)
    (π : Measure (Rd d)) (πγ : ℝ → Measure (Rd d))
    (α 𝔞 δ η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₃ c₄ : ℝ)
    (hα : 0 < α) (h𝔞 : 1 ≤ 𝔞)
    (hH1 : ∀ r, H1 P b σ (B r) f πγ α η₀ c₁) (hH3 : H3 f π πγ η₀ 𝔞 δ c₃)
    (hH4 : ∀ r, H4 P b σ (B r) x₀ η₀ c₁ c₄)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀ ∧ γ₀ ≤ η₀) (R : ℕ) (τ T₀ : ℝ) (hτ : 0 ≤ τ)
    (hT₀ : 0 < T₀) (hτR : 2 * τ ≤ geomHorizon T₀ 𝔞 R) :
    Integrable (estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f) P ∧
      |∫ ω, estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f ω ∂P - ∫ y, f y ∂π|
        ≤ c₃ * lipConst f * levelStep γ₀ R ^ δ
          + 8 * Real.exp (α * γ₀) * c₁ x₀ * lipConst f / (α * T₀) * Real.exp (-α * τ)
            * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) := by
  obtain ⟨Kb, hKb⟩ := hb
  obtain ⟨Kσ, hKσ⟩ := hσ
  have hbc := hKb.continuous
  have hσc := hKσ.continuous
  set T := geomHorizon T₀ 𝔞 with hTdef
  set L := lipConst f
  set p : ℕ → ℝ := fun r => ∫ y, f y ∂(πγ (levelStep γ₀ r)) with hp
  set E : ℝ := Real.exp (α * γ₀) * c₁ x₀ * L * Real.exp (-α * τ) / α with hE
  have hγr : ∀ r, levelStep γ₀ r ∈ Set.Ioc (0 : ℝ) η₀ := fun r =>
    ⟨levelStep_pos hγ₀.1 r, (levelStep_le hγ₀.1 r).trans hγ₀.2⟩
  have hTpos : ∀ r, 0 < T r := fun r => geomHorizon_pos hT₀ 𝔞 r
  have hτT : ∀ r ≤ R, τ ≤ T r / 2 := fun r hr => by
    have := geomHorizon_anti hT₀ h𝔞 hr; simp only [hTdef]; linarith
  -- `c₁(x₀) [f] ≥ 0`
  have hK0 : 0 ≤ c₁ x₀ * L := by
    have h := hH1 0 x₀ γ₀ ⟨hγ₀.1, hγ₀.2⟩ 0
    simp only [Nat.cast_zero, zero_mul, mul_zero, Real.exp_zero, mul_one] at h
    exact (abs_nonneg _).trans h
  have hE0 : 0 ≤ E := by
    simp only [hE]
    have := Real.exp_pos (α * γ₀); have := Real.exp_pos (-α * τ)
    have : 0 ≤ Real.exp (α * γ₀) * (c₁ x₀ * L) := by positivity
    rw [show Real.exp (α * γ₀) * c₁ x₀ * L = Real.exp (α * γ₀) * (c₁ x₀ * L) by ring]
    positivity
  -- per-level bounds
  have hl0 := level_zero_bias (hB 0).1 hbc hσc hf hα πγ (hH1 0) (hH4 0) ⟨hγ₀.1, hγ₀.2⟩ hτ T
    (hTpos 0) (hτT 0 (Nat.zero_le _))
  have hls : ∀ r < R, Integrable (levelTerm b σ x₀ γ₀ τ T B f (r + 1)) P ∧
      |∫ ω, levelTerm b σ x₀ γ₀ τ T B f (r + 1) ω ∂P - (p (r + 1) - p r)| ≤ 4 * E / T (r + 1) := by
    intro r hr
    obtain ⟨h1, h2⟩ := level_succ_bias r (hB (r + 1)).1 hbc hσc hf hα πγ (hH1 (r + 1))
      (hH4 (r + 1)) (hγr r) hτ T (hTpos (r + 1)) (hτT (r + 1) hr)
    refine ⟨h1, h2.trans ?_⟩
    have hexp : Real.exp (α * levelStep γ₀ r) ≤ Real.exp (α * γ₀) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (levelStep_le hγ₀.1 r) hα.le)
    have hc : 0 ≤ c₁ x₀ * L * Real.exp (-α * τ) / (α * T (r + 1)) := by
      have := Real.exp_pos (-α * τ); have := hTpos (r + 1); positivity
    calc 4 * Real.exp (α * levelStep γ₀ r) * c₁ x₀ * L * Real.exp (-α * τ) / (α * T (r + 1))
        = 4 * Real.exp (α * levelStep γ₀ r) * (c₁ x₀ * L * Real.exp (-α * τ) / (α * T (r + 1))) := by
          ring
      _ ≤ 4 * Real.exp (α * γ₀) * (c₁ x₀ * L * Real.exp (-α * τ) / (α * T (r + 1))) := by
          gcongr
      _ = 4 * E / T (r + 1) := by
          simp only [hE]; field_simp
  have hint : ∀ r ∈ Finset.range (R + 1), Integrable (levelTerm b σ x₀ γ₀ τ T B f r) P := by
    intro r hr
    rcases r with _ | r
    · exact hl0.1
    · exact (hls r (by simp at hr; omega)).1
  have hest : estimator b σ x₀ γ₀ R τ T B f
      = fun ω => ∑ r ∈ Finset.range (R + 1), levelTerm b σ x₀ γ₀ τ T B f r ω := rfl
  rw [hest]
  refine ⟨integrable_finsetSum _ hint, ?_⟩
  rw [integral_finsetSum _ hint]
  -- telescoping
  set Il : ℕ → ℝ := fun r => ∫ ω, levelTerm b σ x₀ γ₀ τ T B f r ω ∂P with hIl
  have htel : ∑ r ∈ Finset.range (R + 1), Il r - p R
      = (Il 0 - p 0) + ∑ r ∈ Finset.range R, (Il (r + 1) - (p (r + 1) - p r)) := by
    rw [Finset.sum_range_succ', Finset.sum_sub_distrib, Finset.sum_range_sub (fun r => p r)]
    ring
  have hbiasR : |∑ r ∈ Finset.range (R + 1), Il r - p R|
      ≤ ∑ r ∈ Finset.range (R + 1), 4 * E / T r := by
    have hp0 : p 0 = ∫ y, f y ∂(πγ γ₀) := by simp [hp, levelStep]
    rw [htel, Finset.sum_range_succ', hp0]
    refine (abs_add_le _ _).trans ?_
    rw [add_comm]
    apply add_le_add
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      exact (hls r (Finset.mem_range.mp hr)).2
    · refine hl0.2.trans ?_
      have h0 := hTpos 0
      have : 2 * Real.exp (α * γ₀) * c₁ x₀ * L * Real.exp (-α * τ) / (α * T 0)
          = 2 * E / T 0 := by simp only [hE]; field_simp
      rw [this]
      have : 0 ≤ E / T 0 := div_nonneg hE0 h0.le
      have e2 : 2 * E / T 0 = 2 * (E / T 0) := by ring
      have e4 : 4 * E / T 0 = 4 * (E / T 0) := by ring
      rw [e2, e4]; linarith
  have hsumT : ∑ r ∈ Finset.range (R + 1), 4 * E / T r
      ≤ 8 * E * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) / T₀ := by
    have h := sum_inv_geomHorizon_le hT₀ h𝔞 R
    have e : ∑ r ∈ Finset.range (R + 1), 4 * E / T r
        = 4 * E * ∑ r ∈ Finset.range (R + 1), 1 / geomHorizon T₀ 𝔞 r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_; simp only [hTdef]; ring
    rw [e]
    have h4 : 0 ≤ 4 * E := by linarith
    calc 4 * E * ∑ r ∈ Finset.range (R + 1), 1 / geomHorizon T₀ 𝔞 r
        ≤ 4 * E * (2 * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) / T₀) :=
          mul_le_mul_of_nonneg_left h h4
      _ = _ := by ring
  have hH3R : |∫ y, f y ∂π - p R| ≤ c₃ * L * levelStep γ₀ R ^ δ := hH3.2.2 _ (hγr R)
  have htot : |∑ r ∈ Finset.range (R + 1), Il r - ∫ y, f y ∂π|
      ≤ |∑ r ∈ Finset.range (R + 1), Il r - p R| + |∫ y, f y ∂π - p R| := by
    have := abs_sub_le (∑ r ∈ Finset.range (R + 1), Il r) (p R) (∫ y, f y ∂π)
    rwa [abs_sub_comm (p R)] at this
  have hfin : 8 * E * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) / T₀
      = 8 * Real.exp (α * γ₀) * c₁ x₀ * L / (α * T₀) * Real.exp (-α * τ)
          * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) := by
    simp only [hE]; field_simp
  show |∑ r ∈ Finset.range (R + 1), Il r - ∫ y, f y ∂π| ≤ _
  linarith

end MLLangevin.General


open MLLangevin.General MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (B : ℕ → ℝ≥0 → Ω → Rd d)
    (hB : ∀ r, EthierKurtz.IsStandardBrownian P (B r))
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f)
    (π : Measure (Rd d)) (πγ : ℝ → Measure (Rd d))
    (α 𝔞 δ η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₃ c₄ : ℝ)
    (hα : 0 < α) (h𝔞 : 1 ≤ 𝔞)
    (hH1 : ∀ r, H1 P b σ (B r) f πγ α η₀ c₁) (hH3 : H3 f π πγ η₀ 𝔞 δ c₃)
    (hH4 : ∀ r, H4 P b σ (B r) x₀ η₀ c₁ c₄)
    (γ₀ : ℝ) (hγ₀ : 0 < γ₀ ∧ γ₀ ≤ η₀) (R : ℕ) (τ T₀ : ℝ) (hτ : 0 ≤ τ)
    (hT₀ : 0 < T₀) (hτR : 2 * τ ≤ geomHorizon T₀ 𝔞 R) :
    Integrable (estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f) P ∧
      |∫ ω, estimator b σ x₀ γ₀ R τ (geomHorizon T₀ 𝔞) B f ω ∂P - ∫ y, f y ∂π|
        ≤ c₃ * lipConst f * levelStep γ₀ R ^ δ
          + 8 * Real.exp (α * γ₀) * c₁ x₀ * lipConst f / (α * T₀) * Real.exp (-α * τ)
            * (2 : ℝ) ^ ((1 + 𝔞) / 2 * (R : ℝ)) :=
  bias_estimator_le P B hB b σ hb hσ f hf π πγ α 𝔞 δ η₀ x₀ c₁ c₃ c₄ hα h𝔞 hH1 hH3 hH4 γ₀ hγ₀ R τ T₀ hτ hT₀ hτR
