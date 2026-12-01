-- Prove2me | solution 1 for MLLangevin.General.euler_markov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:21:16.656948+00:00
-- url     : https://prove2.me/submissions/71d79599-f7dc-44f1-9cba-8be36a98ebe2

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting
import Theorems.hex_69.hex_f2.Thm_EthierKurtz_IsStandardBrownian_map_path_eq
import Theorems.hex_ea.hex_7d.Thm_EthierKurtz_IsStandardBrownian_shift
import Theorems.hex_28.hex_4c.Thm_EthierKurtz_IsStandardBrownian_indepFun_shift
import Theorems.hex_d4.hex_99.Thm_ProbabilityTheory_IndepFun_integral_comp_eq_integral_integral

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

/-- Law invariance: expectations of functionals of the scheme do not depend on the driving BM. -/
lemma integral_eulerChain_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    {W : ℝ≥0 → Ω → Rd d} {W' : ℝ≥0 → Ω' → Rd d}
    (hW : EthierKurtz.IsStandardBrownian P W) (hW' : EthierKurtz.IsStandardBrownian P' W')
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ)
    (γ : ℝ) (y : Rd d) (n : ℕ) {F : Rd d → ℝ} (hF : Measurable F) :
    ∫ ω, F (eulerChain b σ γ y W n ω) ∂P = ∫ ω, F (eulerChain b σ γ y W' n ω) ∂P' := by
  have hmeasE : Measurable (fun w : ℝ≥0 → Rd d => F (eulerChain b σ γ y (pathW d) n w)) :=
    hF.comp ((measurable_eulerChain_path hb hσ γ n).comp (measurable_const.prodMk measurable_id))
  have hp : Measurable (fun ω t => W t ω) := measurable_pi_lambda _ hW.1
  have hp' : Measurable (fun ω t => W' t ω) := measurable_pi_lambda _ hW'.1
  simp_rw [eulerChain_eq_path b σ γ y W n, eulerChain_eq_path b σ γ y W' n]
  rw [← integral_map hp.aemeasurable hmeasE.aestronglyMeasurable,
    ← integral_map hp'.aemeasurable hmeasE.aestronglyMeasurable,
    EthierKurtz.IsStandardBrownian.map_path_eq P P' W W' hW hW']

/-- Markov property of the Euler scheme, in integrated form. -/
theorem euler_markov' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → Rd d} (hW : EthierKurtz.IsStandardBrownian P W)
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ)
    {γ : ℝ} (hγ : 0 ≤ γ) (x : Rd d) (k m : ℕ) {Z : Ω → ℝ}
    (hZ : Measurable[pastSigma W (Real.toNNReal ((k : ℝ) * γ))] Z)
    {F : Rd d → ℝ} (hF : Measurable F)
    (hint : Integrable (fun ω => Z ω * F (eulerChain b σ γ x W (k + m) ω)) P) :
    Integrable (fun ω => Z ω * ∫ ω', F (eulerChain b σ γ (eulerChain b σ γ x W k ω) W m ω') ∂P) P ∧
      ∫ ω, Z ω * F (eulerChain b σ γ x W (k + m) ω) ∂P
        = ∫ ω, Z ω * ∫ ω', F (eulerChain b σ γ (eulerChain b σ γ x W k ω) W m ω') ∂P ∂P := by
  set t₀ := Real.toNNReal ((k : ℝ) * γ) with ht₀
  set W' : ℝ≥0 → Ω → Rd d := fun t ω => W (t₀ + t) ω - W t₀ ω with hW'def
  have hW' : EthierKurtz.IsStandardBrownian P W' := hW.shift t₀
  have hle := pastSigma_le hW.1 t₀
  have hXk : Measurable[pastSigma W t₀] (eulerChain b σ γ x W k) :=
    measurable_eulerChain_past hb hσ hγ x W k le_rfl
  set U : Ω → ℝ × Rd d := fun ω => (Z ω, eulerChain b σ γ x W k ω) with hU
  have hUp : Measurable[pastSigma W t₀] U := hZ.prodMk hXk
  have hUm : Measurable U := hUp.mono hle le_rfl
  set Y : Ω → (ℝ≥0 → Rd d) := fun ω t => W' t ω with hY
  have hYm : Measurable Y := measurable_pi_lambda _ hW'.1
  have hind0 : IndepFun Y (fun ω (t : Set.Iic t₀) => W t ω) P := hW.indepFun_shift t₀
  have hindUY : IndepFun U Y P := by
    have h1 : IndepFun (fun ω (t : Set.Iic t₀) => W t ω) Y P := hind0.symm
    rw [IndepFun_iff_Indep] at h1 ⊢
    exact indep_of_indep_of_le_left h1 hUp.comap_le
  set g : (ℝ × Rd d) × (ℝ≥0 → Rd d) → ℝ :=
    fun q => q.1.1 * F (eulerChain b σ γ q.1.2 (pathW d) m q.2) with hg
  have hgm : Measurable g := by
    apply measurable_fst.fst.mul
    exact hF.comp ((measurable_eulerChain_path hb hσ γ m).comp
      (measurable_fst.snd.prodMk measurable_snd))
  have hgU : ∀ ω, g (U ω, Y ω) = Z ω * F (eulerChain b σ γ x W (k + m) ω) := by
    intro ω
    simp only [hg, hU, hY]
    rw [eulerChain_add b σ hγ x W k m ω, eulerChain_eq_path b σ γ _ W' m ω]
  have hint' : Integrable (fun ω => g (U ω, Y ω)) P := by simpa [hgU] using hint
  obtain ⟨h1, h2⟩ := hindUY.integral_comp_eq_integral_integral hUm hYm hgm hint'
  have hinner : ∀ ω, ∫ ω', g (U ω, Y ω') ∂P
      = Z ω * ∫ ω', F (eulerChain b σ γ (eulerChain b σ γ x W k ω) W m ω') ∂P := by
    intro ω
    simp only [hg, hU, hY]
    rw [integral_const_mul]
    congr 1
    simp_rw [← eulerChain_eq_path b σ γ _ W' m]
    exact (integral_eulerChain_eq P P hW hW' hb hσ γ _ m hF).symm
  simp_rw [hinner, hgU] at h1 h2
  exact ⟨h1, h2⟩

end MLLangevin.General

open MLLangevin.General MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → Rd d} (hW : EthierKurtz.IsStandardBrownian P W)
    {b : Rd d → Rd d} {σ : Rd d → (Rd d →L[ℝ] Rd d)} (hb : Continuous b) (hσ : Continuous σ)
    {γ : ℝ} (hγ : 0 ≤ γ) (x : Rd d) (k m : ℕ) {Z : Ω → ℝ}
    (hZ : Measurable[MeasurableSpace.comap
      (fun ω (t : Set.Iic (Real.toNNReal ((k : ℝ) * γ))) => W t ω) inferInstance] Z)
    {F : Rd d → ℝ} (hF : Measurable F)
    (hint : Integrable (fun ω => Z ω * F (eulerChain b σ γ x W (k + m) ω)) P) :
    Integrable (fun ω => Z ω * ∫ ω', F (eulerChain b σ γ (eulerChain b σ γ x W k ω) W m ω') ∂P) P ∧
      ∫ ω, Z ω * F (eulerChain b σ γ x W (k + m) ω) ∂P
        = ∫ ω, Z ω * ∫ ω', F (eulerChain b σ γ (eulerChain b σ γ x W k ω) W m ω') ∂P ∂P :=
  euler_markov' P hW hb hσ hγ x k m hZ hF hint
