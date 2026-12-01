-- Prove2me | solution 1 for MLLangevin.General.variance_levelG_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:29:10.805355+00:00
-- url     : https://prove2.me/submissions/518e933b-2e37-4ae4-96a9-34113042bb1b

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting
import Theorems.hex_97.hex_3f.Thm_MLLangevin_General_euler_markov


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

/-- The generic mixing estimate: a centred `L²` variable measurable w.r.t. the past at `kγ` is
almost uncorrelated with `f(X̄_{k+n})`. -/
lemma markov_mixing_bound (P : Measure Ω) [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → Rd d} (hW : EthierKurtz.IsStandardBrownian P W)
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ)
    {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) {πγ : ℝ → Measure (Rd d)}
    {α η₀ : ℝ} {c₁ : Rd d → ℝ} {c₄ : ℝ} {x₀ : Rd d}
    (hH1 : H1 P b σ W f πγ α η₀ c₁) (hH4 : H4 P b σ W x₀ η₀ c₁ c₄)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (k n : ℕ) {Z : Ω → ℝ}
    (hZp : Measurable[pastSigma W (Real.toNNReal ((k : ℝ) * γ))] Z) (hZ : MemLp Z 2 P)
    (hZ0 : ∫ ω, Z ω ∂P = 0) :
    |∫ ω, Z ω * f (eulerChain b σ γ x₀ W (k + n) ω) ∂P|
      ≤ lpNorm Z 2 P * (lipConst f * Real.exp (-α * ((n : ℝ) * γ)) * c₄) := by
  have hfc : Continuous f := lipConst_continuous hf
  have hL := lipConst_nonneg hf
  have hγ0 : 0 ≤ γ := hγ.1.le
  have hXm : ∀ m, Measurable (eulerChain b σ γ x₀ W m) := fun m =>
    measurable_eulerChain_of hb hσ γ x₀ W m (fun i _ => hW.1 _)
  -- f(X_{k+n}) ∈ L²
  obtain ⟨hmX, -, -⟩ := H4_consequences hH4 hγ (k + n) (hXm _)
  have hfX : MemLp (fun ω => f (eulerChain b σ γ x₀ W (k + n) ω)) 2 P := by
    have h1 : MemLp (fun ω => f (eulerChain b σ γ x₀ W (k + n) ω) - f x₀) 2 P := by
      refine MemLp.of_le (hmX.norm.const_mul (lipConst f)) ?_ ?_
      · exact ((hfc.measurable.comp (hXm _)).sub measurable_const).aestronglyMeasurable
      · exact Filter.Eventually.of_forall (fun ω => by
          simpa [Real.norm_eq_abs, abs_of_nonneg hL] using abs_sub_le_lipConst hf _ x₀)
    have := h1.add (memLp_const (f x₀))
    convert this using 1
    funext ω; simp
  have hint : Integrable (fun ω => Z ω * f (eulerChain b σ γ x₀ W (k + n) ω)) P :=
    hZ.integrable_mul hfX
  obtain ⟨hint2, heq⟩ := euler_markov P hW hb hσ hγ0 x₀ k n hZp hfc.measurable hint
  set φ : Rd d → ℝ := fun y => ∫ ω', f (eulerChain b σ γ y W n ω') ∂P with hφ
  set π' : ℝ := ∫ y, f y ∂(πγ γ)
  -- measurability of φ
  have hφm : Measurable φ := by
    have hj : Measurable (fun p : Rd d × Ω => f (eulerChain b σ γ p.1 W n p.2)) := by
      have : (fun p : Rd d × Ω => f (eulerChain b σ γ p.1 W n p.2)) =
          fun p => f (eulerChain b σ γ p.1 (pathW d) n (fun t => W t p.2)) := by
        funext p; rw [eulerChain_eq_path]
      rw [this]
      exact hfc.measurable.comp ((measurable_eulerChain_path hb hσ γ n).comp
        (measurable_fst.prodMk ((measurable_pi_lambda _ hW.1).comp measurable_snd)))
    exact (hj.stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  set ψ : Ω → ℝ := fun ω => φ (eulerChain b σ γ x₀ W k ω) - π' with hψ
  set K : ℝ := lipConst f * Real.exp (-α * ((n : ℝ) * γ)) with hK
  have hK0 : 0 ≤ K := mul_nonneg hL (Real.exp_pos _).le
  have hψb : ∀ ω, ‖ψ ω‖ ≤ ‖K * c₁ (eulerChain b σ γ x₀ W k ω)‖ := by
    intro ω
    have := hH1 (eulerChain b σ γ x₀ W k ω) γ hγ n
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine this.trans (le_trans (le_of_eq (by simp only [hK]; ring)) (le_abs_self _))
  obtain ⟨-, -, hc1⟩ := H4_consequences hH4 hγ k (hXm _)
  have hψe : eLpNorm ψ 2 P ≤ ENNReal.ofReal (K * c₄) := by
    refine (eLpNorm_mono hψb).trans ?_
    have : (fun ω => K * c₁ (eulerChain b σ γ x₀ W k ω)) =
        K • (fun ω => c₁ (eulerChain b σ γ x₀ W k ω)) := rfl
    rw [this, eLpNorm_const_smul]
    rw [ENNReal.ofReal_mul hK0, Real.enorm_eq_ofReal hK0]
    exact mul_le_mul_right hc1 _
  have hψm : AEStronglyMeasurable ψ P :=
    ((hφm.comp (hXm k)).sub measurable_const).aestronglyMeasurable
  obtain ⟨hψL, hψl⟩ := memLp_of_eLpNorm_le hψm hψe
  -- rewrite the integral
  have hsplit : ∫ ω, Z ω * φ (eulerChain b σ γ x₀ W k ω) ∂P = ∫ ω, Z ω * ψ ω ∂P := by
    have h1 : ∀ ω, Z ω * φ (eulerChain b σ γ x₀ W k ω) = Z ω * ψ ω + Z ω * π' := by
      intro ω; simp only [hψ]; ring
    simp_rw [h1]
    rw [integral_add (f := fun ω => Z ω * ψ ω) (g := fun ω => Z ω * π') (hZ.integrable_mul hψL)
      ((hZ.integrable one_le_two).mul_const _),
      integral_mul_const, hZ0, zero_mul, add_zero]
  rw [heq, hsplit]
  refine (abs_integral_mul_le_lpNorm hZ hψL).trans ?_
  refine mul_le_mul_of_nonneg_left (hψl.trans ?_) lpNorm_nonneg
  have hc4 : 0 ≤ c₄ := hH4.1
  rw [max_eq_left (mul_nonneg hK0 hc4)]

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

/-- Covariance decay along one Euler scheme (level 0). -/
theorem cov_level0_le (P : Measure Ω) [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → Rd d} (hW : EthierKurtz.IsStandardBrownian P W)
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : ∃ K, LipschitzWith K b)
    (hσ : ∃ K, LipschitzWith K σ)
    {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) {πγ : ℝ → Measure (Rd d)}
    {α η₀ : ℝ} {c₁ : Rd d → ℝ} {c₄ : ℝ} {x₀ : Rd d}
    (hH1 : H1 P b σ W f πγ α η₀ c₁) (hH4 : H4 P b σ W x₀ η₀ c₁ c₄)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (j m : ℕ) :
    |cov[fun ω => f (eulerChain b σ γ x₀ W j ω),
        fun ω => f (eulerChain b σ γ x₀ W (j + m) ω); P]|
      ≤ lipConst f ^ 2 * c₄ ^ 2 * Real.exp (-α * ((m : ℝ) * γ)) := by
  have hbc : Continuous b := by obtain ⟨K, hK⟩ := hb; exact hK.continuous
  have hσc : Continuous σ := by obtain ⟨K, hK⟩ := hσ; exact hK.continuous
  have hfc : Continuous f := lipConst_continuous hf
  have hL := lipConst_nonneg hf
  have hc4 : 0 ≤ c₄ := hH4.1
  obtain ⟨hA, hAl⟩ := memLp_f_chain hW.1 hbc hσc hf hH4 hγ j
  obtain ⟨hB, -⟩ := memLp_f_chain hW.1 hbc hσc hf hH4 hγ (j + m)
  rw [covariance_eq_integral_centered_mul hA hB]
  set Z : Ω → ℝ := fun ω => f (eulerChain b σ γ x₀ W j ω)
    - ∫ ω', f (eulerChain b σ γ x₀ W j ω') ∂P with hZ
  have hZp : Measurable[pastSigma W (Real.toNNReal ((j : ℝ) * γ))] Z :=
    (hfc.measurable.comp (measurable_eulerChain_past hbc hσc hγ.1.le x₀ W j le_rfl)).sub
      measurable_const
  have hZL : MemLp Z 2 P := hA.sub (memLp_const _)
  have hZ0 : ∫ ω, Z ω ∂P = 0 := by
    simp only [hZ]
    rw [integral_sub (hA.integrable one_le_two) (integrable_const _)]
    simp
  have h := markov_mixing_bound P hW hbc hσc hf hH1 hH4 hγ j m hZp hZL hZ0
  refine h.trans ?_
  have hZl : lpNorm Z 2 P ≤ lipConst f * c₄ :=
    (lpNorm_sub_integral_le hA (f x₀)).trans hAl
  calc lpNorm Z 2 P * (lipConst f * Real.exp (-α * ((m : ℝ) * γ)) * c₄)
      ≤ (lipConst f * c₄) * (lipConst f * Real.exp (-α * ((m : ℝ) * γ)) * c₄) :=
        mul_le_mul_of_nonneg_right hZl (by positivity)
    _ = _ := by ring

/-- Covariance bounds for the correcting process `G^γ` at coarse grid cells. -/
theorem cov_levelG_le (P : Measure Ω) [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → Rd d} (hW : EthierKurtz.IsStandardBrownian P W)
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : ∃ K, LipschitzWith K b)
    (hσ : ∃ K, LipschitzWith K σ)
    {f : Rd d → ℝ} (hf : ∃ K, LipschitzWith K f) {πγ : ℝ → Measure (Rd d)}
    {α 𝔞 η₀ : ℝ} {c₁ : Rd d → ℝ} {c₂ c₄ : ℝ} {x₀ : Rd d}
    (hH1 : H1 P b σ W f πγ α η₀ c₁) (hH2 : H2 P b σ W x₀ η₀ 𝔞 c₂)
    (hH4 : H4 P b σ W x₀ η₀ c₁ c₄)
    {γ : ℝ} (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (j m : ℕ) :
    |cov[fun ω => f (eulerChain b σ (γ / 2) x₀ W (2 * j) ω) - f (eulerChain b σ γ x₀ W j ω),
        fun ω => f (eulerChain b σ (γ / 2) x₀ W (2 * (j + m)) ω)
          - f (eulerChain b σ γ x₀ W (j + m) ω); P]|
      ≤ min (lipConst f ^ 2 * c₂ ^ 2 * γ ^ 𝔞)
          (2 * lipConst f ^ 2 * c₂ * c₄ * γ ^ (𝔞 / 2) * Real.exp (-α * ((m : ℝ) * γ))) := by
  have hbc : Continuous b := by obtain ⟨K, hK⟩ := hb; exact hK.continuous
  have hσc : Continuous σ := by obtain ⟨K, hK⟩ := hσ; exact hK.continuous
  have hfc : Continuous f := lipConst_continuous hf
  have hL := lipConst_nonneg hf
  have hc4 : 0 ≤ c₄ := hH4.1
  have hc2 : 0 < c₂ := hH2.1
  have hγ2 : γ / 2 ∈ Set.Ioc (0 : ℝ) η₀ := ⟨by linarith [hγ.1], by linarith [hγ.1, hγ.2]⟩
  have hpow : 0 ≤ γ ^ (𝔞 / 2) := Real.rpow_nonneg hγ.1.le _
  set Gf : ℕ → Ω → ℝ := fun n ω =>
    f (eulerChain b σ (γ / 2) x₀ W (2 * n) ω) - f (eulerChain b σ γ x₀ W n ω) with hGf
  -- L² facts for G
  have hG : ∀ n, MemLp (Gf n) 2 P ∧ lpNorm (Gf n) 2 P ≤ lipConst f * (c₂ * γ ^ (𝔞 / 2)) := by
    intro n
    obtain ⟨h1, -⟩ := memLp_f_chain hW.1 hbc hσc hf hH4 hγ2 (2 * n)
    obtain ⟨h2, -⟩ := memLp_f_chain hW.1 hbc hσc hf hH4 hγ n
    refine ⟨h1.sub h2, ?_⟩
    have hXc : Measurable (eulerChain b σ γ x₀ W n) :=
      measurable_eulerChain_of hbc hσc γ x₀ W n (fun i _ => hW.1 _)
    have hXf : Measurable (eulerChain b σ (γ / 2) x₀ W (2 * n)) :=
      measurable_eulerChain_of hbc hσc (γ / 2) x₀ W (2 * n) (fun i _ => hW.1 _)
    obtain ⟨hD, hDl⟩ := memLp_of_eLpNorm_le (hXc.sub hXf).aestronglyMeasurable
      (hH2.2 γ hγ n)
    have hb' : ∀ ω, |Gf n ω| ≤ lipConst f *
        ‖eulerChain b σ γ x₀ W n ω - eulerChain b σ (γ / 2) x₀ W (2 * n) ω‖ := by
      intro ω
      simp only [hGf]
      rw [norm_sub_rev]
      exact abs_sub_le_lipConst hf _ _
    refine (lpNorm_le_of_le_mul hL hD hb').trans (mul_le_mul_of_nonneg_left ?_ hL)
    refine hDl.trans (le_of_eq ?_)
    exact max_eq_left (mul_nonneg hc2.le hpow)
  have hGl0 : ∀ n, lpNorm (fun ω => Gf n ω - 0) 2 P ≤ lipConst f * (c₂ * γ ^ (𝔞 / 2)) := by
    intro n; simpa using (hG n).2
  apply le_min
  · -- Cauchy–Schwarz
    refine (abs_covariance_le (hG j).1 (hG (j + m)).1 0 0).trans ?_
    calc lpNorm (fun ω => Gf j ω - 0) 2 P * lpNorm (fun ω => Gf (j + m) ω - 0) 2 P
        ≤ (lipConst f * (c₂ * γ ^ (𝔞 / 2))) * (lipConst f * (c₂ * γ ^ (𝔞 / 2))) :=
          mul_le_mul (hGl0 j) (hGl0 (j + m)) lpNorm_nonneg (by positivity)
      _ = lipConst f ^ 2 * c₂ ^ 2 * γ ^ 𝔞 := by
          have : γ ^ (𝔞 / 2) * γ ^ (𝔞 / 2) = γ ^ 𝔞 := by
            rw [← Real.rpow_add hγ.1]; ring_nf
          calc _ = lipConst f ^ 2 * c₂ ^ 2 * (γ ^ (𝔞 / 2) * γ ^ (𝔞 / 2)) := by ring
            _ = _ := by rw [this]
  · -- mixing
    obtain ⟨hA, -⟩ := hG j
    obtain ⟨hB, -⟩ := hG (j + m)
    rw [covariance_eq_integral_centered_mul hA hB]
    set Z : Ω → ℝ := fun ω => Gf j ω - ∫ ω', Gf j ω' ∂P with hZ
    have hpast : Real.toNNReal (((2 * j : ℕ) : ℝ) * (γ / 2)) = Real.toNNReal ((j : ℝ) * γ) := by
      congr 1; push_cast; ring
    have hZp : Measurable[pastSigma W (Real.toNNReal ((j : ℝ) * γ))] Z := by
      have h1 := measurable_eulerChain_past hbc hσc (by linarith [hγ.1] : (0:ℝ) ≤ γ / 2) x₀ W
        (2 * j) (t₀ := Real.toNNReal ((j : ℝ) * γ)) (le_of_eq hpast)
      have h2 := measurable_eulerChain_past hbc hσc hγ.1.le x₀ W j le_rfl
      exact ((hfc.measurable.comp h1).sub (hfc.measurable.comp h2)).sub measurable_const
    have hZp' : Measurable[pastSigma W (Real.toNNReal (((2 * j : ℕ) : ℝ) * (γ / 2)))] Z := by
      rw [hpast]; exact hZp
    have hZL : MemLp Z 2 P := hA.sub (memLp_const _)
    have hZ0 : ∫ ω, Z ω ∂P = 0 := by
      simp only [hZ]
      rw [integral_sub (hA.integrable one_le_two) (integrable_const _)]
      simp
    have hZl : lpNorm Z 2 P ≤ lipConst f * (c₂ * γ ^ (𝔞 / 2)) :=
      (lpNorm_sub_integral_le hA 0).trans (hGl0 j)
    have hfine := markov_mixing_bound P hW hbc hσc hf hH1 hH4 hγ2 (2 * j) (2 * m) hZp' hZL hZ0
    have hcoarse := markov_mixing_bound P hW hbc hσc hf hH1 hH4 hγ j m hZp hZL hZ0
    have e2 : ((2 * m : ℕ) : ℝ) * (γ / 2) = (m : ℝ) * γ := by push_cast; ring
    rw [e2] at hfine
    have eidx : 2 * j + 2 * m = 2 * (j + m) := by ring
    rw [eidx] at hfine
    obtain ⟨hf1, -⟩ := memLp_f_chain hW.1 hbc hσc hf hH4 hγ2 (2 * (j + m))
    obtain ⟨hf2, -⟩ := memLp_f_chain hW.1 hbc hσc hf hH4 hγ (j + m)
    have hsplit : ∫ ω, Z ω * Gf (j + m) ω ∂P
        = ∫ ω, Z ω * f (eulerChain b σ (γ / 2) x₀ W (2 * (j + m)) ω) ∂P
          - ∫ ω, Z ω * f (eulerChain b σ γ x₀ W (j + m) ω) ∂P := by
      rw [← integral_sub (f := fun ω => Z ω * f (eulerChain b σ (γ / 2) x₀ W (2 * (j + m)) ω))
        (g := fun ω => Z ω * f (eulerChain b σ γ x₀ W (j + m) ω))
        (hZL.integrable_mul hf1) (hZL.integrable_mul hf2)]
      congr 1; funext ω; simp only [hGf]; ring
    have hsplit' : ∫ ω, (Gf j ω - ∫ ω', Gf j ω' ∂P) * Gf (j + m) ω ∂P
        = ∫ ω, Z ω * Gf (j + m) ω ∂P := rfl
    simp only [hGf] at hsplit' ⊢
    rw [hsplit', hsplit]
    refine (abs_sub _ _).trans ?_
    set E := lipConst f * Real.exp (-α * ((m : ℝ) * γ)) * c₄ with hE
    have hE0 : 0 ≤ E := by positivity
    calc _ ≤ lpNorm Z 2 P * E + lpNorm Z 2 P * E := add_le_add hfine hcoarse
      _ = 2 * lpNorm Z 2 P * E := by ring
      _ ≤ 2 * (lipConst f * (c₂ * γ ^ (𝔞 / 2))) * E := by gcongr
      _ = _ := by simp only [hE]; ring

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

end MLLangevin.General


namespace MLLangevin.General

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

lemma sum_rho_dist_le (ρ : ℕ → ℝ) (hρ : ∀ m, 0 ≤ ρ m) (N j : ℕ) (hj : j < N) :
    ∑ k ∈ Finset.range N, ρ (Nat.dist j k) ≤ 2 * ∑ m ∈ Finset.range N, ρ m := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun k => k ≤ j)]
  have h1 : ∑ k ∈ (Finset.range N).filter (fun k => k ≤ j), ρ (Nat.dist j k)
      ≤ ∑ m ∈ Finset.range N, ρ m := by
    have e : ∑ k ∈ (Finset.range N).filter (fun k => k ≤ j), ρ (Nat.dist j k)
        = ∑ m ∈ ((Finset.range N).filter (fun k => k ≤ j)).image (fun k => j - k), ρ m := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_filter] at hk
        congr 1
        rw [Nat.dist_comm, Nat.dist_eq_sub_of_le hk.2]
      · intro a ha b hb hab
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
        simp only at hab
        omega
    rw [e]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hm ⊢
      obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hm
      omega
    · intro m _ _; exact hρ m
  have h2 : ∑ k ∈ (Finset.range N).filter (fun k => ¬ k ≤ j), ρ (Nat.dist j k)
      ≤ ∑ m ∈ Finset.range N, ρ m := by
    have e : ∑ k ∈ (Finset.range N).filter (fun k => ¬ k ≤ j), ρ (Nat.dist j k)
        = ∑ m ∈ ((Finset.range N).filter (fun k => ¬ k ≤ j)).image (fun k => k - j), ρ m := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro k hk
        simp only [Finset.mem_filter] at hk
        congr 1
        rw [Nat.dist_eq_sub_of_le (by omega)]
      · intro a ha b hb hab
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb
        simp only at hab
        omega
    rw [e]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hm ⊢
      obtain ⟨k, ⟨hk1, hk2⟩, rfl⟩ := hm
      omega
    · intro m _ _; exact hρ m
  linarith

/-- Variance of a weighted sum with covariances controlled by a function of the lag. -/
theorem variance_weighted_sum_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ) (hZ : ∀ k, MemLp (Z k) 2 P) (γ : ℝ)
    (w : ℕ → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hwγ : ∀ k, w k ≤ γ) (ρ : ℕ → ℝ) (hρ : ∀ m, 0 ≤ ρ m)
    (hcov : ∀ j m, |cov[Z j, Z (j + m); P]| ≤ ρ m) (N : ℕ) :
    variance (fun ω => ∑ k ∈ Finset.range N, w k * Z k ω) P
      ≤ 2 * γ * (∑ k ∈ Finset.range N, w k) * ∑ m ∈ Finset.range N, ρ m := by
  have hcov' : ∀ j k, |cov[Z j, Z k; P]| ≤ ρ (Nat.dist j k) := by
    intro j k
    rcases le_total j k with h | h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      have : Nat.dist j (j + m) = m := by unfold Nat.dist; omega
      rw [this]; exact hcov j m
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
      have : Nat.dist (k + m) k = m := by unfold Nat.dist; omega
      rw [this, covariance_comm]; exact hcov k m
  have hmem : ∀ k ∈ Finset.range N, MemLp (fun ω => w k * Z k ω) 2 P :=
    fun k _ => (hZ k).const_mul (w k)
  have hS : MemLp (fun ω => ∑ k ∈ Finset.range N, w k * Z k ω) 2 P := by
    have := memLp_finsetSum' (Finset.range N) hmem
    convert this using 1
    funext ω; simp [Finset.sum_apply]
  rw [← covariance_self hS.1.aemeasurable]
  rw [covariance_fun_sum_fun_sum' hmem hmem]
  have hγ0 : ∀ k, 0 ≤ γ := fun k => (hw0 k).trans (hwγ k)
  calc ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, cov[fun ω => w j * Z j ω, fun ω => w k * Z k ω; P]
      = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, w j * w k * cov[Z j, Z k; P] := by
        apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro k _
        rw [covariance_const_mul_left, covariance_const_mul_right]; ring
    _ ≤ ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, w j * (γ * ρ (Nat.dist j k)) := by
        apply Finset.sum_le_sum; intro j _; apply Finset.sum_le_sum; intro k _
        have h1 := hcov' j k
        have h2 : w j * w k * cov[Z j, Z k; P] ≤ w j * w k * |cov[Z j, Z k; P]| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hw0 j) (hw0 k))
        refine h2.trans ?_
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (hw0 j)
        exact mul_le_mul (hwγ k) h1 (abs_nonneg _) (hγ0 0)
    _ = ∑ j ∈ Finset.range N, w j * (γ * ∑ k ∈ Finset.range N, ρ (Nat.dist j k)) := by
        apply Finset.sum_congr rfl; intro j _
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ∑ j ∈ Finset.range N, w j * (γ * (2 * ∑ m ∈ Finset.range N, ρ m)) := by
        apply Finset.sum_le_sum; intro j hj
        apply mul_le_mul_of_nonneg_left _ (hw0 j)
        apply mul_le_mul_of_nonneg_left _ (hγ0 0)
        exact sum_rho_dist_le ρ hρ N j (Finset.mem_range.mp hj)
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- `1 − e^{−x} ≥ x/2` on `[0,1]`. -/
lemma one_sub_exp_neg_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 : Real.exp (-x) * (1 + x) ≤ 1 := by
    have := Real.add_one_le_exp x
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [le_div_iff₀ (by linarith)]; exact h1
  have h3 : 1 / (1 + x) ≤ 1 - x / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- geometric sum -/
lemma sum_geom_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, q ^ m ≤ 1 / (1 - q) := by
  rw [le_div_iff₀ (by linarith)]
  have := geom_sum_mul_neg q N
  rw [this]
  have : 0 ≤ q ^ N := pow_nonneg hq0 N
  linarith

/-- the truncated sum of `min(A, B q^m)` -/
lemma sum_min_geom_le {A B q : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (M N : ℕ) :
    ∑ m ∈ Finset.range N, min A (B * q ^ m) ≤ M * A + B * q ^ M / (1 - q) := by
  have hpt : ∀ m, min A (B * q ^ m) ≤ (if m < M then A else 0) + B * q ^ M * q ^ (m - M) *
      (if m < M then 0 else 1) := by
    intro m
    split_ifs with h
    · simp [min_le_left]
    · push Not at h
      have : q ^ m = q ^ M * q ^ (m - M) := by rw [← pow_add]; congr 1; omega
      simp only [add_zero, zero_add, mul_one]
      rw [mul_assoc, ← this]; exact min_le_right _ _
  refine (Finset.sum_le_sum (fun m _ => hpt m)).trans ?_
  rw [Finset.sum_add_distrib]
  apply add_le_add
  · calc ∑ m ∈ Finset.range N, (if m < M then A else 0)
        ≤ ∑ m ∈ Finset.range M, A := by
          rw [← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; exact hm.2
          · intro _ _ _; exact hA
      _ = M * A := by simp
  · calc ∑ m ∈ Finset.range N, B * q ^ M * q ^ (m - M) * (if m < M then 0 else 1)
        ≤ ∑ m ∈ Finset.Ico M (M + N), B * q ^ M * q ^ (m - M) := by
          rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun m => m < M)]
          have e1 : ∑ m ∈ (Finset.range N).filter (fun m => m < M),
              B * q ^ M * q ^ (m - M) * (if m < M then 0 else 1) = 0 := by
            apply Finset.sum_eq_zero; intro m hm
            simp only [Finset.mem_filter] at hm; simp [hm.2]
          rw [e1, zero_add]
          have e2 : ∑ m ∈ (Finset.range N).filter (fun m => ¬ m < M),
              B * q ^ M * q ^ (m - M) * (if m < M then 0 else 1)
              = ∑ m ∈ (Finset.range N).filter (fun m => ¬ m < M), B * q ^ M * q ^ (m - M) := by
            apply Finset.sum_congr rfl; intro m hm
            simp only [Finset.mem_filter] at hm; simp [hm.2]
          rw [e2]
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro m hm
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hm ⊢
            omega
          · intro _ _ _; positivity
      _ = ∑ j ∈ Finset.range N, B * q ^ M * q ^ j := by
          rw [Finset.sum_Ico_eq_sum_range]; simp
      _ = B * q ^ M * ∑ j ∈ Finset.range N, q ^ j := by rw [Finset.mul_sum]
      _ ≤ B * q ^ M * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left (sum_geom_le hq0 hq1 N) (by positivity)
      _ = B * q ^ M / (1 - q) := by ring

end MLLangevin.General


namespace MLLangevin.General

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {d : ℕ}

lemma gridPt_sub_le (γ τ T : ℝ) (hγ : 0 ≤ γ) (k : ℕ) :
    gridPt γ τ T (k + 1) - gridPt γ τ T k ≤ γ := by
  unfold gridPt
  have h1 : min T (((k + 1 : ℕ) : ℝ) * γ) ≤ min T ((k : ℝ) * γ) + γ := by
    push_cast
    rcases le_total T ((k : ℝ) * γ) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
  have : max τ (min T (((k + 1 : ℕ) : ℝ) * γ)) ≤ max τ (min T ((k : ℝ) * γ)) + γ := by
    apply max_le
    · linarith [le_max_left τ (min T ((k : ℝ) * γ))]
    · linarith [le_max_right τ (min T ((k : ℝ) * γ))]
  linarith

lemma gridPt_sum (γ τ T : ℝ) (hτ : 0 ≤ τ) (hτT : τ ≤ T) (N : ℕ) (hN : T ≤ (N : ℝ) * γ) :
    ∑ k ∈ Finset.range N, (gridPt γ τ T (k + 1) - gridPt γ τ T k) = T - τ := by
  rw [Finset.sum_range_sub (gridPt γ τ T), gridPt_zero γ τ T hτ, gridPt_of_le γ τ T hτT N hN]

/-- generic: the variance of an occupation average of a grid-indexed sequence -/
lemma variance_occupation_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (Z : ℕ → Ω → ℝ) (hZ : ∀ k, MemLp (Z k) 2 P) (ρ : ℕ → ℝ)
    (hρ : ∀ m, 0 ≤ ρ m) (hcov : ∀ j m, |cov[Z j, Z (j + m); P]| ≤ ρ m)
    {γ τ T : ℝ} (hγ : 0 < γ) (hτ : 0 ≤ τ) (hτT : τ < T) (S : ℝ)
    (hS : ∀ N, 2 * γ * ∑ m ∈ Finset.range N, ρ m ≤ S) :
    evariance (fun ω => (T - τ)⁻¹ * ∫ s in τ..T, Z ⌊s / γ⌋₊ ω) P
      ≤ ENNReal.ofReal (S / (T - τ)) := by
  set N := ⌈T / γ⌉₊ with hNdef
  have hN : T ≤ (N : ℝ) * γ := by
    have := Nat.le_ceil (T / γ)
    rw [div_le_iff₀ hγ] at this; exact this
  set w : ℕ → ℝ := fun k => gridPt γ τ T (k + 1) - gridPt γ τ T k with hw
  have hrep : ∀ ω, ∫ s in τ..T, Z ⌊s / γ⌋₊ ω = ∑ k ∈ Finset.range N, w k * Z k ω := by
    intro ω
    rw [intervalIntegral_floor_eq_sum (fun k => Z k ω) hγ hτ hτT.le N hN]
    simp [hw, smul_eq_mul]
  simp_rw [hrep]
  have hmem : MemLp (fun ω => ∑ k ∈ Finset.range N, w k * Z k ω) 2 P := by
    have := memLp_finsetSum' (Finset.range N) (fun k _ => (hZ k).const_mul (w k))
    convert this using 1; funext ω; simp [Finset.sum_apply]
  have hTτ : 0 < T - τ := by linarith
  rw [evariance_mul, ← ofReal_variance hmem, ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hv := variance_weighted_sum_le Z hZ γ w (fun k => by
      simp only [hw]; linarith [gridPt_mono γ τ T hγ.le k])
    (fun k => gridPt_sub_le γ τ T hγ.le k) ρ hρ hcov N
  rw [show ∑ k ∈ Finset.range N, w k = T - τ from gridPt_sum γ τ T hτ hτT.le N hN] at hv
  have hS' := hS N
  calc (T - τ)⁻¹ ^ 2 * variance (fun ω => ∑ k ∈ Finset.range N, w k * Z k ω) P
      ≤ (T - τ)⁻¹ ^ 2 * (2 * γ * (T - τ) * ∑ m ∈ Finset.range N, ρ m) :=
        mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ = (2 * γ * ∑ m ∈ Finset.range N, ρ m) / (T - τ) := by field_simp
    _ ≤ S / (T - τ) := div_le_div_of_nonneg_right hS' hTτ.le

lemma log_inv_ge_half {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ ≤ 1 / 2) : 1 / 2 ≤ Real.log (1 / γ) := by
  have h2 : (2 : ℝ) ≤ 1 / γ := by rw [le_div_iff₀ hγ]; linarith
  have := Real.log_le_log (by norm_num) h2
  have hl2 := Real.log_two_gt_d9
  linarith

lemma rpow_half_mul_self {γ : ℝ} (hγ : 0 < γ) (a : ℝ) : γ ^ (a / 2) * γ ^ (a / 2) = γ ^ a := by
  rw [← Real.rpow_add hγ]; ring_nf

/-- the numerical estimate behind Lemma 3.2 -/
lemma lemma32_numeric {α γ L c₂ c₄ 𝔞 : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hαγ : α * γ ≤ 1)
    (hγ2 : γ ≤ 1 / 2) (hL : 0 ≤ L) (hc₂ : 0 < c₂) (hc₄ : 0 ≤ c₄) (h𝔞 : 1 ≤ 𝔞 ∧ 𝔞 ≤ 2) (N : ℕ) :
    2 * γ * ∑ m ∈ Finset.range N, min (L ^ 2 * c₂ ^ 2 * γ ^ 𝔞)
        (2 * L ^ 2 * c₂ * c₄ * γ ^ (𝔞 / 2) * Real.exp (-α * γ) ^ m)
      ≤ 16 * Real.exp 1 * α⁻¹ * max (c₂ ^ 2) (c₂ * c₄) * L ^ 2 * γ ^ 𝔞 * Real.log (1 / γ) := by
  set ℓ := Real.log (1 / γ) with hℓ
  have hℓ2 : 1 / 2 ≤ ℓ := log_inv_ge_half hγ hγ2
  set x := α * γ with hx
  have hx0 : 0 < x := mul_pos hα hγ
  set q := Real.exp (-x) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := by
    have : Real.exp (-x) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    simpa [hq] using this
  have h1q : x / 2 ≤ 1 - q := one_sub_exp_neg_ge hx0.le hαγ
  set g := γ ^ 𝔞 with hg
  set h := γ ^ (𝔞 / 2) with hh
  have hh0 : 0 ≤ h := Real.rpow_nonneg hγ.le _
  have hgh : h * h = g := rpow_half_mul_self hγ 𝔞
  have hg0 : 0 ≤ g := by rw [← hgh]; positivity
  set D := max (c₂ ^ 2) (c₂ * c₄) with hD
  have hD1 : c₂ ^ 2 ≤ D := le_max_left _ _
  have hD2 : c₂ * c₄ ≤ D := le_max_right _ _
  set A := L ^ 2 * c₂ ^ 2 * g with hA
  set B := 2 * L ^ 2 * c₂ * c₄ * h with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  set M := ⌈𝔞 * ℓ / (2 * x)⌉₊ with hM
  have hMle : (M : ℝ) ≤ 𝔞 * ℓ / (2 * x) + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity))).le
  have hMge : 𝔞 * ℓ / (2 * x) ≤ M := Nat.le_ceil _
  -- q^M ≤ h
  have hqM : q ^ M ≤ h := by
    rw [hq, ← Real.exp_nat_mul]
    have e : h = Real.exp (-(𝔞 * ℓ / 2)) := by
      rw [hh, Real.rpow_def_of_pos hγ, hℓ, one_div, Real.log_inv]; ring_nf
    rw [e, Real.exp_le_exp]
    have : 𝔞 * ℓ / 2 ≤ (M : ℝ) * x := by
      have h3 := mul_le_mul_of_nonneg_right hMge hx0.le
      have e2 : 𝔞 * ℓ / (2 * x) * x = 𝔞 * ℓ / 2 := by field_simp
      rw [e2] at h3; exact h3
    linarith
  have hsum : ∑ m ∈ Finset.range N, min A (B * q ^ m) ≤ M * A + B * q ^ M / (1 - q) :=
    sum_min_geom_le hA0 hB0 hq0 hq1 M N
  have hterm1 : (M : ℝ) * A ≤ (𝔞 * ℓ / (2 * x) + 1) * A := mul_le_mul_of_nonneg_right hMle hA0
  have hterm2 : B * q ^ M / (1 - q) ≤ B * h / (x / 2) := by
    apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hqM hB0) (by positivity) h1q
  have hγα : γ ≤ 1 / α := by rw [le_div_iff₀ hα]; linarith
  -- the main chain
  have key : 2 * γ * ((𝔞 * ℓ / (2 * x) + 1) * A + B * h / (x / 2))
      = 𝔞 * ℓ / α * A + 2 * γ * A + 4 / α * (B * h) := by
    rw [hx]; field_simp; ring
  have hBh : B * h = 2 * L ^ 2 * c₂ * c₄ * g := by rw [hB, ← hgh]; ring
  have hP : 0 ≤ L ^ 2 * D * g / α := by
    have : 0 ≤ D := le_trans (sq_nonneg _) hD1
    positivity
  have t1 : 𝔞 * ℓ / α * A ≤ 2 * ℓ * (L ^ 2 * D * g / α) := by
    rw [hA]
    have : L ^ 2 * c₂ ^ 2 * g ≤ L ^ 2 * D * g := by gcongr
    have hℓ0 : 0 ≤ ℓ := by linarith
    calc 𝔞 * ℓ / α * (L ^ 2 * c₂ ^ 2 * g) ≤ 2 * ℓ / α * (L ^ 2 * D * g) := by
          gcongr
          · exact h𝔞.2
      _ = _ := by ring
  have t2 : 2 * γ * A ≤ 4 * ℓ * (L ^ 2 * D * g / α) := by
    rw [hA]
    have : L ^ 2 * c₂ ^ 2 * g ≤ L ^ 2 * D * g := by gcongr
    calc 2 * γ * (L ^ 2 * c₂ ^ 2 * g) ≤ 2 * (1 / α) * (L ^ 2 * D * g) := by gcongr
      _ = 2 * (L ^ 2 * D * g / α) := by ring
      _ ≤ 4 * ℓ * (L ^ 2 * D * g / α) := by nlinarith
  have t3 : 4 / α * (B * h) ≤ 16 * ℓ * (L ^ 2 * D * g / α) := by
    rw [hBh]
    have : L ^ 2 * (c₂ * c₄) * g ≤ L ^ 2 * D * g := by gcongr
    calc 4 / α * (2 * L ^ 2 * c₂ * c₄ * g) = 8 * (L ^ 2 * (c₂ * c₄) * g / α) := by ring
      _ ≤ 8 * (L ^ 2 * D * g / α) := by gcongr
      _ ≤ 16 * ℓ * (L ^ 2 * D * g / α) := by nlinarith
  have he : (22 : ℝ) ≤ 16 * Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hℓ0 : 0 ≤ ℓ := by linarith
  have hfin : 2 * γ * ∑ m ∈ Finset.range N, min A (B * q ^ m)
      ≤ 22 * ℓ * (L ^ 2 * D * g / α) := by
    calc 2 * γ * ∑ m ∈ Finset.range N, min A (B * q ^ m)
        ≤ 2 * γ * ((𝔞 * ℓ / (2 * x) + 1) * A + B * h / (x / 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith
      _ = 𝔞 * ℓ / α * A + 2 * γ * A + 4 / α * (B * h) := key
      _ ≤ 22 * ℓ * (L ^ 2 * D * g / α) := by linarith
  have hqe : Real.exp (-α * γ) = q := by rw [hq, hx, neg_mul]
  rw [hqe]
  calc 2 * γ * ∑ m ∈ Finset.range N, min A (B * q ^ m)
      ≤ 22 * ℓ * (L ^ 2 * D * g / α) := hfin
    _ ≤ 16 * Real.exp 1 * ℓ * (L ^ 2 * D * g / α) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he hℓ0) hP
    _ = _ := by ring

theorem variance_levelG_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → Rd d) (hW : EthierKurtz.IsStandardBrownian P W)
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f) (πγ : ℝ → Measure (Rd d))
    (α 𝔞 η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₂ c₄ : ℝ)
    (hα : 0 < α) (h𝔞 : 1 ≤ 𝔞 ∧ 𝔞 ≤ 2)
    (hH1 : H1 P b σ W f πγ α η₀ c₁) (hH2 : H2 P b σ W x₀ η₀ 𝔞 c₂)
    (hH4 : H4 P b σ W x₀ η₀ c₁ c₄)
    (τ T : ℝ) (hτ : 0 ≤ τ) (hτT : τ < T)
    (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (hαγ : α * γ ≤ 1) (hγ2 : γ ≤ 1 / 2) :
    evariance (fun ω => (T - τ)⁻¹ * ∫ s in τ..T, Gproc b σ f γ x₀ W s ω) P
      ≤ ENNReal.ofReal (16 * Real.exp 1 * α⁻¹ * max (c₂ ^ 2) (c₂ * c₄) * lipConst f ^ 2
          / (T - τ) * γ ^ 𝔞 * Real.log (1 / γ)) := by
  have hbc : Continuous b := by obtain ⟨K, hK⟩ := hb; exact hK.continuous
  have hσc : Continuous σ := by obtain ⟨K, hK⟩ := hσ; exact hK.continuous
  have hγ2' : γ / 2 ∈ Set.Ioc (0 : ℝ) η₀ := ⟨by linarith [hγ.1], by linarith [hγ.2, hγ.1]⟩
  set Z : ℕ → Ω → ℝ := fun n ω =>
    f (eulerChain b σ (γ / 2) x₀ W (2 * n) ω) - f (eulerChain b σ γ x₀ W n ω) with hZ
  have hZm : ∀ k, MemLp (Z k) 2 P := by
    intro k
    exact (memLp_f_chain hW.1 hbc hσc hf hH4 hγ2' (2 * k)).1.sub
      (memLp_f_chain hW.1 hbc hσc hf hH4 hγ k).1
  set ρ : ℕ → ℝ := fun m => min (lipConst f ^ 2 * c₂ ^ 2 * γ ^ 𝔞)
    (2 * lipConst f ^ 2 * c₂ * c₄ * γ ^ (𝔞 / 2) * Real.exp (-α * γ) ^ m) with hρ
  have hc₂ : 0 < c₂ := hH2.1
  have hc₄ : 0 ≤ c₄ := hH4.1
  have hL := lipConst_nonneg hf
  have hρ0 : ∀ m, 0 ≤ ρ m := by
    intro m
    have : 0 ≤ γ ^ 𝔞 := Real.rpow_nonneg hγ.1.le _
    have : 0 ≤ γ ^ (𝔞 / 2) := Real.rpow_nonneg hγ.1.le _
    exact le_min (by positivity) (by positivity)
  have hcov : ∀ j m, |cov[Z j, Z (j + m); P]| ≤ ρ m := by
    intro j m
    have := cov_levelG_le P hW hb hσ hf hH1 hH2 hH4 hγ j m
    have e : Real.exp (-α * ((m : ℝ) * γ)) = Real.exp (-α * γ) ^ m := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e] at this
    exact this
  have h := variance_occupation_le Z hZm ρ hρ0 hcov hγ.1 hτ hτT
    (16 * Real.exp 1 * α⁻¹ * max (c₂ ^ 2) (c₂ * c₄) * lipConst f ^ 2 * γ ^ 𝔞 * Real.log (1 / γ))
    (fun N => lemma32_numeric hα hγ.1 hαγ hγ2 hL hc₂ hc₄ h𝔞 N)
  have hG : (fun ω => (T - τ)⁻¹ * ∫ s in τ..T, Gproc b σ f γ x₀ W s ω)
      = (fun ω => (T - τ)⁻¹ * ∫ s in τ..T, Z ⌊s / γ⌋₊ ω) := rfl
  rw [hG]
  refine h.trans (le_of_eq ?_)
  congr 1
  ring

theorem variance_level0_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → Rd d) (hW : EthierKurtz.IsStandardBrownian P W)
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f) (πγ : ℝ → Measure (Rd d))
    (α η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₄ : ℝ) (hα : 0 < α)
    (hH1 : H1 P b σ W f πγ α η₀ c₁) (hH4 : H4 P b σ W x₀ η₀ c₁ c₄)
    (τ T : ℝ) (hτ : 0 ≤ τ) (hτT : τ < T)
    (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (hαγ : α * γ ≤ 1) :
    evariance (fun ω => (T - τ)⁻¹ * ∫ s in τ..T, f (eulerChain b σ γ x₀ W ⌊s / γ⌋₊ ω)) P
      ≤ ENNReal.ofReal (4 * lipConst f ^ 2 * c₄ ^ 2 / (α * (T - τ))) := by
  have hbc : Continuous b := by obtain ⟨K, hK⟩ := hb; exact hK.continuous
  have hσc : Continuous σ := by obtain ⟨K, hK⟩ := hσ; exact hK.continuous
  set Z : ℕ → Ω → ℝ := fun n ω => f (eulerChain b σ γ x₀ W n ω) with hZ
  have hZm : ∀ k, MemLp (Z k) 2 P := fun k => (memLp_f_chain hW.1 hbc hσc hf hH4 hγ k).1
  set q := Real.exp (-α * γ) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hx0 : 0 < α * γ := mul_pos hα hγ.1
  have hq1 : q < 1 := by
    have : Real.exp (-α * γ) < Real.exp 0 := Real.exp_lt_exp.mpr (by nlinarith)
    simpa [hq] using this
  have h1q : α * γ / 2 ≤ 1 - q := by
    have := one_sub_exp_neg_ge hx0.le hαγ
    rwa [hq, neg_mul]
  set ρ : ℕ → ℝ := fun m => lipConst f ^ 2 * c₄ ^ 2 * q ^ m with hρ
  have hρ0 : ∀ m, 0 ≤ ρ m := fun m => by positivity
  have hcov : ∀ j m, |cov[Z j, Z (j + m); P]| ≤ ρ m := by
    intro j m
    have := cov_level0_le P hW hb hσ hf hH1 hH4 hγ j m
    have e : Real.exp (-α * ((m : ℝ) * γ)) = q ^ m := by
      rw [hq, ← Real.exp_nat_mul]; ring_nf
    rw [e] at this
    exact this
  have hS : ∀ N, 2 * γ * ∑ m ∈ Finset.range N, ρ m ≤ 4 * lipConst f ^ 2 * c₄ ^ 2 / α := by
    intro N
    have hsum : ∑ m ∈ Finset.range N, ρ m = lipConst f ^ 2 * c₄ ^ 2 * ∑ m ∈ Finset.range N, q ^ m := by
      rw [Finset.mul_sum]
    rw [hsum]
    have hg := sum_geom_le hq0 hq1 N
    have hK : 0 ≤ lipConst f ^ 2 * c₄ ^ 2 := by positivity
    calc 2 * γ * (lipConst f ^ 2 * c₄ ^ 2 * ∑ m ∈ Finset.range N, q ^ m)
        ≤ 2 * γ * (lipConst f ^ 2 * c₄ ^ 2 * (1 / (1 - q))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith [hγ.1])
          exact mul_le_mul_of_nonneg_left hg hK
      _ ≤ 2 * γ * (lipConst f ^ 2 * c₄ ^ 2 * (1 / (α * γ / 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith [hγ.1])
          apply mul_le_mul_of_nonneg_left _ hK
          exact one_div_le_one_div_of_le (by positivity) h1q
      _ = 4 * lipConst f ^ 2 * c₄ ^ 2 / α := by
          have hγ0 : γ ≠ 0 := hγ.1.ne'
          field_simp
          ring
  have h := variance_occupation_le Z hZm ρ hρ0 hcov hγ.1 hτ hτT _ hS
  refine h.trans (le_of_eq ?_)
  congr 1
  field_simp

end MLLangevin.General

open MLLangevin.General MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → Rd d) (hW : EthierKurtz.IsStandardBrownian P W)
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f) (πγ : ℝ → Measure (Rd d))
    (α 𝔞 η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₂ c₄ : ℝ)
    (hα : 0 < α) (h𝔞 : 1 ≤ 𝔞 ∧ 𝔞 ≤ 2)
    (hH1 : H1 P b σ W f πγ α η₀ c₁) (hH2 : H2 P b σ W x₀ η₀ 𝔞 c₂)
    (hH4 : H4 P b σ W x₀ η₀ c₁ c₄)
    (τ T : ℝ) (hτ : 0 ≤ τ) (hτT : τ < T)
    (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) η₀) (hαγ : α * γ ≤ 1) (hγ2 : γ ≤ 1 / 2) :
    evariance (fun ω => (T - τ)⁻¹ * ∫ s in τ..T, Gproc b σ f γ x₀ W s ω) P
      ≤ ENNReal.ofReal (16 * Real.exp 1 * α⁻¹ * max (c₂ ^ 2) (c₂ * c₄) * lipConst f ^ 2
          / (T - τ) * γ ^ 𝔞 * Real.log (1 / γ)) :=
  variance_levelG_le P W hW b σ hb hσ f hf πγ α 𝔞 η₀ x₀ c₁ c₂ c₄ hα h𝔞 hH1 hH2 hH4 τ T hτ hτT
    γ hγ hαγ hγ2
