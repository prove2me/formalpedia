-- Prove2me | solution 1 for StatComplexityDMFull.Disagreement.decoupling_disagreement
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:42:34.01713+00:00
-- url     : https://prove2.me/submissions/8c591152-a528-42bd-8518-c6f73e04f652

import Mathlib
import Definitions.hex_53.hex_21.Def_StatComplexityDMFull_Disagreement_RadonLaw
import Definitions.hex_78.hex_f4.Def_StatComplexityDMFull_Disagreement_Coefficient

set_option autoImplicit false

open MeasureTheory StatComplexityDMFull.Disagreement

lemma intA' (a S u : ℝ) (ha : a ≤ S) (hu : u ≤ S) :
    ∫ t in Set.Ioc a S, (if t < u then (1:ℝ) else 0) = max (u - a) 0 := by
  have : (fun t : ℝ => if t < u then (1:ℝ) else 0) = (Set.Iio u).indicator (fun _ => (1:ℝ)) := by
    ext t; simp [Set.indicator]
  rw [this, setIntegral_indicator measurableSet_Iio]
  have h2 : Set.Ioc a S ∩ Set.Iio u = Set.Ioo a u := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by linarith⟩, h3⟩
  rw [h2, setIntegral_const]
  simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal']

lemma intB' (m e S : ℝ) (he : 0 < e) (he1 : e ≤ S) (hm : m ≤ S) :
    ∫ t in Set.Ioc e S, (if m < t then (t^2)⁻¹ else 0) = 1 / max m e - 1 / S := by
  have hb : max m e ≤ S := max_le hm he1
  have hb0 : 0 < max m e := lt_of_lt_of_le he (le_max_right _ _)
  have : (fun t : ℝ => if m < t then (t^2)⁻¹ else 0) = (Set.Ioi m).indicator (fun t => (t^2)⁻¹) := by
    ext t; simp [Set.indicator]
  rw [this, setIntegral_indicator measurableSet_Ioi]
  have h2 : Set.Ioc e S ∩ Set.Ioi m = Set.Ioc (max m e) S := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioi, max_lt_iff]
    tauto
  rw [h2, ← intervalIntegral.integral_of_le hb]
  set c := max m e
  have key : ∫ x in c..S, (x^2)⁻¹ = (-(S)⁻¹) - (-c⁻¹) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => -x⁻¹)
    · intro x hx
      rw [Set.uIcc_of_le hb] at hx
      have : x ≠ 0 := by linarith [hx.1]
      have h := (hasDerivAt_inv this).neg
      simpa [Pi.neg_def] using h
    · apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.inv₀ (continuousOn_id.pow 2)
      intro x hx
      rw [Set.uIcc_of_le hb] at hx
      have : x ≠ 0 := by linarith [hx.1]
      simpa using this
  rw [key]; ring


lemma integrable_prod_bdd {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ]
    (T : Set ℝ) (hT : MeasurableSet T) (hTf : volume T < ⊤) (f : Z × ℝ → ℝ) (hf : Measurable f)
    (K : ℝ) (hb : ∀ z, ∀ s ∈ T, |f (z, s)| ≤ K) :
    Integrable f (μ.prod (volume.restrict T)) := by
  haveI : IsFiniteMeasure (volume.restrict T) := ⟨by simpa [Measure.restrict_apply_univ] using hTf⟩
  refine Integrable.mono' (integrable_const K) hf.aestronglyMeasurable ?_
  have h1 : μ.prod (volume.restrict T) = (μ.restrict Set.univ).prod (volume.restrict T) := by
    rw [Measure.restrict_univ]
  rw [h1, Measure.prod_restrict]
  apply ae_restrict_of_forall_mem (MeasurableSet.univ.prod hT)
  rintro ⟨z, s⟩ hzs
  simpa using hb z s hzs.2

theorem core {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (X m : Z → ℝ) (hX : Measurable X) (hm : Measurable m)
    (e c S Θ : ℝ) (he : 0 < e) (hc : 0 < c) (heS : e ≤ S) (hcS : c ^ 2 ≤ S)
    (hmS : ∀ z, m z ≤ S) (hXS : ∀ z, X z ^ 2 ≤ S) (hΘ : 0 ≤ Θ)
    (hP : ∀ t s : ℝ, c ^ 2 ≤ t → e ≤ s → μ.real {z | t < X z ^ 2 ∧ m z < s} ≤ Θ * s / t) :
    ∫ z, max (X z ^ 2 - c ^ 2) 0 * (1 / max (m z) e - 1 / S) ∂μ
      ≤ Θ * Real.log (S / e) * Real.log (S / c ^ 2) := by
  have hS0 : 0 < S := lt_of_lt_of_le he heS
  have hc2 : 0 < c ^ 2 := by positivity
  set C : Z → ℝ := fun z => 1 / max (m z) e - 1 / S with hCdef
  have hC0 : ∀ z, 0 ≤ C z := fun z => by
    simp only [hCdef]
    have : 1 / S ≤ 1 / max (m z) e :=
      one_div_le_one_div_of_le (lt_of_lt_of_le he (le_max_right _ _)) (max_le (hmS z) heS)
    linarith
  have hC1 : ∀ z, C z ≤ 1 / e := fun z => by
    simp only [hCdef]
    have : 1 / max (m z) e ≤ 1 / e := one_div_le_one_div_of_le he (le_max_right _ _)
    have : 0 ≤ 1 / S := by positivity
    linarith
  have hCm : Measurable C := by
    simp only [hCdef]
    exact ((measurable_const.div (hm.max measurable_const))).sub measurable_const
  set A : Z → ℝ → ℝ := fun z t => if t < X z ^ 2 then 1 else 0 with hAdef
  have hAm : Measurable (fun p : Z × ℝ => A p.1 p.2) := by
    simp only [hAdef]
    exact Measurable.ite (measurableSet_lt measurable_snd ((hX.pow_const 2).comp measurable_fst))
      measurable_const measurable_const
  have hA01 : ∀ z t, 0 ≤ A z t ∧ A z t ≤ 1 := fun z t => by
    simp only [hAdef]; split_ifs <;> norm_num
  set νt := volume.restrict (Set.Ioc (c ^ 2) S) with hνt
  have hJ : ∀ z, max (X z ^ 2 - c ^ 2) 0 * (1 / max (m z) e - 1 / S) = ∫ t, A z t * C z ∂νt := by
    intro z
    rw [integral_mul_const]
    simp only [hAdef, hνt]
    rw [intA' (c ^ 2) S (X z ^ 2) hcS (hXS z)]
  simp_rw [hJ]
  have hint1 : Integrable (Function.uncurry fun z t => A z t * C z) (μ.prod νt) := by
    apply integrable_prod_bdd μ (Set.Ioc (c ^ 2) S) measurableSet_Ioc (by simp) _ _ (1 / e)
    · intro z s hs
      have := hA01 z s
      show |A z s * C z| ≤ 1 / e
      rw [abs_of_nonneg (mul_nonneg this.1 (hC0 z))]
      calc A z s * C z ≤ 1 * (1 / e) := mul_le_mul this.2 (hC1 z) (hC0 z) zero_le_one
        _ = 1 / e := one_mul _
    · exact hAm.mul (hCm.comp measurable_fst)
  rw [integral_integral_swap hint1]
  -- inner bound
  have hinner : ∀ t ∈ Set.Ioc (c ^ 2) S, ∫ z, A z t * C z ∂μ ≤ Θ / t * Real.log (S / e) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hc2 ht.1.le
    set B : Z → ℝ → ℝ := fun z s => if m z < s then (s ^ 2) ⁻¹ else 0 with hBdef
    set νs := volume.restrict (Set.Ioc e S) with hνs
    have hBm : Measurable (fun p : Z × ℝ => A p.1 t * B p.1 p.2) := by
      have h1 : Measurable (fun p : Z × ℝ => A p.1 t) := by
        simp only [hAdef]
        exact Measurable.ite (measurableSet_lt measurable_const ((hX.pow_const 2).comp measurable_fst))
          measurable_const measurable_const
      have h2 : Measurable (fun p : Z × ℝ => B p.1 p.2) := by
        simp only [hBdef]
        exact Measurable.ite (measurableSet_lt (hm.comp measurable_fst) measurable_snd)
          ((measurable_snd.pow_const 2).inv) measurable_const
      exact h1.mul h2
    have hcalc : ∀ z, A z t * C z = ∫ s, A z t * B z s ∂νs := by
      intro z
      rw [integral_const_mul]
      simp only [hBdef, hνs, hCdef]
      rw [intB' (m z) e S he heS (hmS z)]
    simp_rw [hcalc]
    have hint2 : Integrable (Function.uncurry fun z s => A z t * B z s) (μ.prod νs) := by
      apply integrable_prod_bdd μ (Set.Ioc e S) measurableSet_Ioc (by simp) _ hBm (1 / e ^ 2)
      intro z s hs
      have hs0 : 0 < s := lt_of_lt_of_le he hs.1.le
      have h1 := hA01 z t
      show |A z t * B z s| ≤ 1 / e ^ 2
      have h2 : B z s ≤ 1 / e ^ 2 := by
        simp only [hBdef]
        split_ifs
        · rw [one_div]
          exact inv_anti₀ (by positivity) (by nlinarith [hs.1])
        · positivity
      have h3 : 0 ≤ B z s := by simp only [hBdef]; split_ifs <;> positivity
      rw [abs_of_nonneg (mul_nonneg h1.1 h3)]
      calc A z t * B z s ≤ 1 * (1 / e ^ 2) := mul_le_mul h1.2 h2 h3 zero_le_one
        _ = 1 / e ^ 2 := one_mul _
    rw [integral_integral_swap hint2]
    have hpt : ∀ s ∈ Set.Ioc e S, ∫ z, A z t * B z s ∂μ ≤ Θ / t * s⁻¹ := by
      intro s hs
      have hs0 : 0 < s := lt_of_lt_of_le he hs.1.le
      have hind : (fun z => A z t * B z s) =
          Set.indicator {z | t < X z ^ 2 ∧ m z < s} (fun _ => (s ^ 2)⁻¹) := by
        ext z
        simp only [hAdef, hBdef, Set.indicator, Set.mem_setOf_eq]
        by_cases h1 : t < X z ^ 2 <;> by_cases h2 : m z < s <;> simp [h1, h2]
      have hmeas : MeasurableSet {z | t < X z ^ 2 ∧ m z < s} :=
        (measurableSet_lt measurable_const (hX.pow_const 2)).inter (measurableSet_lt hm measurable_const)
      rw [hind, integral_indicator_const _ hmeas]
      have := hP t s ht.1.le hs.1.le
      calc μ.real {z | t < X z ^ 2 ∧ m z < s} • (s ^ 2)⁻¹ ≤ (Θ * s / t) * (s ^ 2)⁻¹ := by
            rw [smul_eq_mul]; exact mul_le_mul_of_nonneg_right this (by positivity)
        _ = Θ / t * s⁻¹ := by field_simp
    have hint3 := hint2.integral_prod_right
    have hgi : Integrable (fun s : ℝ => Θ / t * s⁻¹) νs := by
      show IntegrableOn _ (Set.Ioc e S) volume
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le heS]
      apply ContinuousOn.intervalIntegrable
      apply ContinuousOn.mul continuousOn_const
      apply ContinuousOn.inv₀ continuousOn_id
      intro s hs
      rw [Set.uIcc_of_le heS] at hs
      have : s ≠ 0 := by linarith [hs.1]
      simpa using this
    have := setIntegral_mono_on (μ := volume) hint3 hgi measurableSet_Ioc hpt
    refine le_trans this (le_of_eq ?_)
    rw [integral_const_mul, ← intervalIntegral.integral_of_le heS, integral_inv_of_pos he hS0]
  -- outer
  have hgi : IntegrableOn (fun t : ℝ => Θ * Real.log (S / e) * t⁻¹) (Set.Ioc (c ^ 2) S) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hcS]
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.inv₀ continuousOn_id
    intro s hs
    rw [Set.uIcc_of_le hcS] at hs
    have : s ≠ 0 := by linarith [hs.1]
    simpa using this
  have hfi : IntegrableOn (fun t => ∫ z, A z t * C z ∂μ) (Set.Ioc (c ^ 2) S) volume := by
    have := hint1.integral_prod_right
    exact this
  have := setIntegral_mono_on hfi hgi measurableSet_Ioc (fun t ht => by
    refine le_trans (hinner t ht) (le_of_eq ?_)
    ring)
  refine le_trans this (le_of_eq ?_)
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hcS, integral_inv_of_pos hc2 hS0]

/-- pointwise AM-GM step -/
lemma pt_bound (x Δ η b h u : ℝ) (hΔ : 0 < Δ) (hη : 0 < η) (hb : 0 < b) (hx : 0 ≤ x)
    (hu : u = x ^ 2) (hh : h = max (u - Δ ^ 2) 0 / b) :
    x ≤ Δ + η / 2 * b + 1 / (2 * η) * h := by
  have hh0 : 0 ≤ h := by rw [hh]; positivity
  by_cases hxD : x ≤ Δ
  · have : 0 ≤ η / 2 * b := by positivity
    have : 0 ≤ 1 / (2 * η) * h := by positivity
    linarith
  · push_neg at hxD
    set v := x - Δ with hv
    have hv0 : 0 < v := by linarith
    have key : v ≤ η * b / 2 + v ^ 2 / (2 * η * b) := by
      rw [← sub_nonneg]
      have : η * b / 2 + v ^ 2 / (2 * η * b) - v = (η * b - v) ^ 2 / (2 * η * b) := by
        field_simp; ring
      rw [this]; positivity
    have hv2 : v ^ 2 ≤ max (u - Δ ^ 2) 0 := by
      refine le_trans ?_ (le_max_left _ _)
      rw [hu, hv]; nlinarith
    have : v ^ 2 / (2 * η * b) ≤ 1 / (2 * η) * h := by
      rw [hh]
      have : 1 / (2 * η) * (max (u - Δ ^ 2) 0 / b) = max (u - Δ ^ 2) 0 / (2 * η * b) := by
        field_simp
      rw [this]
      exact div_le_div_of_nonneg_right hv2 (by positivity)
    have : x = Δ + v := by rw [hv]; ring
    have e2 : η / 2 * b = η * b / 2 := by ring
    linarith

lemma bridge {Z A : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    (F : Set (A → ℝ)) (R : ℝ) (hR : 0 ≤ R) (hF : ∀ f ∈ F, ∀ a, |f a| ≤ R)
    (fz : Z → A → ℝ) (hfz : ∀ z, fz z ∈ F) (a : Z → A)
    (hdiag : AEStronglyMeasurable (fun z => |fz z (a z)|) μ)
    (hcross : AEStronglyMeasurable (fun zz : Z × Z => (fz zz.1 (a zz.2)) ^ 2) (μ.prod μ))
    (γ : ℝ) (hγ : 0 < γ) (Δ : ℝ) (hΔ : 0 < Δ) (r : ℝ) (hr1 : 1 ≤ r)
    (hr : ∀ d s : ℝ, Δ ≤ d → γ⁻¹ ≤ s →
      d ^ 2 / s ^ 2 * pullbackProb μ a (disagreementEvent μ a F d s) ≤ r) :
    (∫ z, |fz z (a z)| ∂μ) - γ * ∫ z, (∫ z', (fz z (a z')) ^ 2 ∂μ) ∂μ
      ≤ 2 * Δ + 6 * Real.log (max (R * γ) (Real.exp 1)) ^ 2 / γ * r := by
  set X : Z → ℝ := fun z => |fz z (a z)| with hXdef
  set m : Z → ℝ := fun z => ∫ z', (fz z (a z')) ^ 2 ∂μ with hmdef
  set L := Real.log (max (R * γ) (Real.exp 1)) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _))).mpr (le_max_right _ _)
  have hX0 : ∀ z, 0 ≤ X z := fun z => abs_nonneg _
  have hXR : ∀ z, X z ≤ R := fun z => hF _ (hfz z) _
  have hm0 : ∀ z, 0 ≤ m z := fun z => integral_nonneg (fun _ => sq_nonneg _)
  have hmR : ∀ z, m z ≤ R ^ 2 := by
    intro z
    have : ∫ z', (fz z (a z')) ^ 2 ∂μ ≤ ∫ z', R ^ 2 ∂μ := by
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (integrable_const _)
        (ae_of_all _ (fun z' => ?_))
      have := hF _ (hfz z) (a z')
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    simpa using this
  have hmae : AEStronglyMeasurable m μ := hcross.integral_prod_right'
  have hQ0 : 0 ≤ ∫ z, m z ∂μ := integral_nonneg hm0
  set Q := ∫ z, m z ∂μ with hQdef
  have hIR : ∫ z, X z ∂μ ≤ R := by
    have : ∫ z, X z ∂μ ≤ ∫ z, R ∂μ :=
      integral_mono_of_nonneg (ae_of_all _ hX0) (integrable_const _) (ae_of_all _ hXR)
    simpa using this
  have hI0 : 0 ≤ ∫ z, X z ∂μ := integral_nonneg hX0
  have hcr : 0 ≤ 6 * L ^ 2 / γ * r := by
    have : 0 ≤ r := by linarith
    positivity
  show ∫ z, X z ∂μ - γ * Q ≤ _
  by_cases hΔR : R ≤ Δ
  · have : 0 ≤ γ * Q := by positivity
    linarith
  push_neg at hΔR
  -- main case Δ < R
  set ε := γ⁻¹ with hεdef
  have hε : 0 < ε := inv_pos.mpr hγ
  set Rm := max R ε with hRm
  have hRmpos : 0 < Rm := lt_of_lt_of_le hε (le_max_right _ _)
  set S := Rm ^ 2 with hSdef
  set c0 := max Δ ε with hc0
  have hc0pos : 0 < c0 := lt_of_lt_of_le hε (le_max_right _ _)
  have hc0Rm : c0 ≤ Rm := max_le (le_trans hΔR.le (le_max_left _ _)) (le_max_right _ _)
  have hc0S : c0 ^ 2 ≤ S := pow_le_pow_left₀ hc0pos.le hc0Rm 2
  set e := ε ^ 2 with hedef
  have hepos : 0 < e := by positivity
  have heS : e ≤ S := pow_le_pow_left₀ hε.le (le_max_right _ _) 2
  have hec : e ≤ c0 ^ 2 := pow_le_pow_left₀ hε.le (le_max_right _ _) 2
  have hSpos : 0 < S := by positivity
  -- measurable versions
  have hXae : AEMeasurable X μ := hdiag.aemeasurable
  have hmae' : AEMeasurable m μ := hmae.aemeasurable
  set X2 : Z → ℝ := fun z => min (max (hXae.mk X z) 0) Rm with hX2def
  set m2 : Z → ℝ := fun z => min (max (hmae'.mk m z) 0) S with hm2def
  have hX2m : Measurable X2 := (hXae.measurable_mk.max measurable_const).min measurable_const
  have hm2m : Measurable m2 := (hmae'.measurable_mk.max measurable_const).min measurable_const
  have hRRm : R ≤ Rm := le_max_left _ _
  have hXe : X =ᵐ[μ] X2 := by
    filter_upwards [hXae.ae_eq_mk] with z hz
    simp only [hX2def]
    rw [← hz, max_eq_left (hX0 z), min_eq_left (le_trans (hXR z) hRRm)]
  have hme : m =ᵐ[μ] m2 := by
    filter_upwards [hmae'.ae_eq_mk] with z hz
    simp only [hm2def]
    rw [← hz, max_eq_left (hm0 z), min_eq_left (le_trans (hmR z) (pow_le_pow_left₀ hR hRRm 2))]
  have hX20 : ∀ z, 0 ≤ X2 z := fun z => le_min (le_max_right _ _) hRmpos.le
  have hX2S : ∀ z, X2 z ^ 2 ≤ S := fun z =>
    pow_le_pow_left₀ (hX20 z) (min_le_right _ _) 2
  have hm20 : ∀ z, 0 ≤ m2 z := fun z => le_min (le_max_right _ _) hSpos.le
  have hm2S : ∀ z, m2 z ≤ S := fun z => min_le_right _ _
  have hint_X : ∫ z, X z ∂μ = ∫ z, X2 z ∂μ := integral_congr_ae hXe
  have hint_m : Q = ∫ z, m2 z ∂μ := integral_congr_ae hme
  -- the event bound
  have hP : ∀ t s : ℝ, c0 ^ 2 ≤ t → e ≤ s → μ.real {z | t < X2 z ^ 2 ∧ m2 z < s} ≤ r * s / t := by
    intro t s ht hs
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hs0 : 0 < s := lt_of_lt_of_le hepos hs
    have hD : Δ ≤ Real.sqrt t := by
      calc Δ ≤ c0 := le_max_left _ _
        _ = Real.sqrt (c0 ^ 2) := (Real.sqrt_sq hc0pos.le).symm
        _ ≤ Real.sqrt t := Real.sqrt_le_sqrt ht
    have hE : ε ≤ Real.sqrt s := by
      calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
        _ ≤ Real.sqrt s := Real.sqrt_le_sqrt hs
    have hst : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
    have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs0.le
    have hcongr : μ.real {z | t < X2 z ^ 2 ∧ m2 z < s} = μ.real {z | t < X z ^ 2 ∧ m z < s} := by
      apply measureReal_congr
      filter_upwards [hXe, hme] with z h1 h2
      simp only [eq_iff_iff]
      show (t < X2 z ^ 2 ∧ m2 z < s) ↔ (t < X z ^ 2 ∧ m z < s)
      rw [h1, h2]
    rw [hcongr]
    have hsub : {z | t < X z ^ 2 ∧ m z < s} ⊆
        a ⁻¹' disagreementEvent μ a F (Real.sqrt t) (Real.sqrt s) := by
      rintro z ⟨h1, h2⟩
      refine ⟨fz z, hfz z, ?_, ?_⟩
      · have := Real.sqrt_lt_sqrt ht0.le h1
        simp only [hXdef] at this
        rwa [Real.sqrt_sq (abs_nonneg _)] at this
      · show ∫ z', (fz z (a z')) ^ 2 ∂μ ≤ _
        rw [hss]; exact h2.le
    have h1 : μ.real {z | t < X z ^ 2 ∧ m z < s} ≤
        pullbackProb μ a (disagreementEvent μ a F (Real.sqrt t) (Real.sqrt s)) :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have h2 := hr (Real.sqrt t) (Real.sqrt s) hD hE
    rw [hst, hss] at h2
    have h4 : pullbackProb μ a (disagreementEvent μ a F (Real.sqrt t) (Real.sqrt s)) ≤ r * s / t := by
      rw [le_div_iff₀ ht0]
      have := h2
      rw [div_mul_eq_mul_div, div_le_iff₀ hs0] at this
      linarith
    exact le_trans h1 h4
  have hcore := core μ X2 m2 hX2m hm2m e c0 S r hepos hc0pos heS hc0S hm2S hX2S (by linarith) hP
  set J2 : Z → ℝ := fun z => max (X2 z ^ 2 - c0 ^ 2) 0 * (1 / max (m2 z) e - 1 / S) with hJ2def
  have hJ2m : Measurable J2 := by
    simp only [hJ2def]
    exact (((hX2m.pow_const 2).sub measurable_const).max measurable_const).mul
      ((measurable_const.div (hm2m.max measurable_const)).sub measurable_const)
  have hJ20 : ∀ z, 0 ≤ J2 z := fun z => by
    simp only [hJ2def]
    apply mul_nonneg (le_max_right _ _)
    have : 1 / S ≤ 1 / max (m2 z) e :=
      one_div_le_one_div_of_le (lt_of_lt_of_le hepos (le_max_right _ _)) (max_le (hm2S z) heS)
    linarith
  have hJ2b : ∀ z, J2 z ≤ S * (1 / e) := fun z => by
    simp only [hJ2def]
    have h1 : max (X2 z ^ 2 - c0 ^ 2) 0 ≤ S := max_le (by nlinarith [hX2S z]) hSpos.le
    have h2 : 1 / max (m2 z) e - 1 / S ≤ 1 / e := by
      have : 1 / max (m2 z) e ≤ 1 / e := one_div_le_one_div_of_le hepos (le_max_right _ _)
      have : 0 ≤ 1 / S := by positivity
      linarith
    have h3 : 0 ≤ 1 / max (m2 z) e - 1 / S := by
      have : 1 / S ≤ 1 / max (m2 z) e :=
        one_div_le_one_div_of_le (lt_of_lt_of_le hepos (le_max_right _ _)) (max_le (hm2S z) heS)
      linarith
    exact mul_le_mul h1 h2 h3 hSpos.le
  have hJ2i : Integrable J2 μ := by
    refine Integrable.mono' (integrable_const (S * (1 / e))) hJ2m.aestronglyMeasurable
      (ae_of_all _ (fun z => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hJ20 z)]; exact hJ2b z
  have hm2i : Integrable m2 μ := by
    refine Integrable.mono' (integrable_const S) hm2m.aestronglyMeasurable
      (ae_of_all _ (fun z => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hm20 z)]; exact hm2S z
  have hX2i : Integrable X2 μ := by
    refine Integrable.mono' (integrable_const Rm) hX2m.aestronglyMeasurable
      (ae_of_all _ (fun z => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (hX20 z)]; exact min_le_right _ _
  -- pointwise
  have hpt : ∀ z, X2 z ≤ c0 + γ * (m2 z + e) + 1 / (4 * γ) * (1 + J2 z) := by
    intro z
    have hb0 : 0 < max (m2 z) e := lt_of_lt_of_le hepos (le_max_right _ _)
    have h := pt_bound (X2 z) c0 (2 * γ) (max (m2 z) e) (max (X2 z ^ 2 - c0 ^ 2) 0 / max (m2 z) e)
      (X2 z ^ 2) hc0pos (by positivity) hb0 (hX20 z) rfl rfl
    have hbm : max (m2 z) e ≤ m2 z + e := max_le (by linarith) (by linarith [hm20 z])
    have hmax : max (X2 z ^ 2 - c0 ^ 2) 0 ≤ S := max_le (by nlinarith [hX2S z]) hSpos.le
    have hmax0 : 0 ≤ max (X2 z ^ 2 - c0 ^ 2) 0 := le_max_right _ _
    have hh : max (X2 z ^ 2 - c0 ^ 2) 0 / max (m2 z) e
        = max (X2 z ^ 2 - c0 ^ 2) 0 / S + J2 z := by
      simp only [hJ2def]; field_simp; ring
    have hle1 : max (X2 z ^ 2 - c0 ^ 2) 0 / S ≤ 1 := by
      rw [div_le_one hSpos]; exact hmax
    have h1 : 2 * γ / 2 * max (m2 z) e ≤ γ * (m2 z + e) := by
      have : 2 * γ / 2 = γ := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hbm hγ.le
    have h2 : 1 / (2 * (2 * γ)) * (max (X2 z ^ 2 - c0 ^ 2) 0 / max (m2 z) e)
        ≤ 1 / (4 * γ) * (1 + J2 z) := by
      rw [hh]
      have : 1 / (2 * (2 * γ)) = 1 / (4 * γ) := by ring
      rw [this]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith
  have hgi : Integrable (fun z => c0 + γ * (m2 z + e) + 1 / (4 * γ) * (1 + J2 z)) μ :=
    ((integrable_const c0).add ((hm2i.add (integrable_const e)).const_mul γ)).add
      (((integrable_const 1).add hJ2i).const_mul _)
  have hmono := integral_mono hX2i hgi hpt
  have hgval : ∫ z, (c0 + γ * (m2 z + e) + 1 / (4 * γ) * (1 + J2 z)) ∂μ
      = c0 + γ * (∫ z, m2 z ∂μ + e) + 1 / (4 * γ) * (1 + ∫ z, J2 z ∂μ) := by
    have hi1 : Integrable (fun z => γ * (m2 z + e)) μ := (hm2i.add (integrable_const e)).const_mul γ
    have hi2 : Integrable (fun z => 1 / (4 * γ) * (1 + J2 z)) μ :=
      ((integrable_const 1).add hJ2i).const_mul _
    have hi3 : Integrable (fun z => c0 + γ * (m2 z + e)) μ := (integrable_const c0).add hi1
    rw [integral_add hi3 hi2, integral_add (integrable_const c0) hi1, integral_const_mul,
      integral_add hm2i (integrable_const e), integral_const_mul,
      integral_add (integrable_const 1) hJ2i]
    simp

  have hMpos : 0 < max (R * γ) (Real.exp 1) := lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _)
  have hSe : S / e ≤ (max (R * γ) (Real.exp 1)) ^ 2 := by
    rw [div_le_iff₀ hepos]
    have h1 : Rm ≤ max (R * γ) (Real.exp 1) * ε := by
      apply max_le
      · have : R = R * γ * ε := by rw [hεdef]; field_simp
        calc R = R * γ * ε := this
          _ ≤ max (R * γ) (Real.exp 1) * ε := mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le
      · have : (1:ℝ) ≤ max (R * γ) (Real.exp 1) :=
          le_trans (by linarith [Real.add_one_le_exp 1]) (le_max_right _ _)
        nlinarith
    calc S = Rm ^ 2 := rfl
      _ ≤ (max (R * γ) (Real.exp 1) * ε) ^ 2 := pow_le_pow_left₀ hRmpos.le h1 2
      _ = max (R * γ) (Real.exp 1) ^ 2 * e := by rw [hedef]; ring
  have hlogA : Real.log (S / e) ≤ 2 * L := by
    have := Real.log_le_log (by positivity) hSe
    rw [Real.log_pow] at this
    simpa [hLdef] using this
  have hlogB : Real.log (S / c0 ^ 2) ≤ Real.log (S / e) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hSpos.le hepos hec)
  have hlogB0 : 0 ≤ Real.log (S / c0 ^ 2) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr hc0S)
  have hcore' : ∫ z, J2 z ∂μ ≤ r * Real.log (S / e) * Real.log (S / c0 ^ 2) := hcore
  have hK : ∫ z, J2 z ∂μ ≤ 4 * (r * L ^ 2) := by
    refine le_trans hcore' ?_
    have hr0 : 0 ≤ r := by linarith
    have h1 : Real.log (S / e) * Real.log (S / c0 ^ 2) ≤ (2 * L) * (2 * L) :=
      mul_le_mul hlogA (le_trans hlogB hlogA) hlogB0 (by linarith)
    calc r * Real.log (S / e) * Real.log (S / c0 ^ 2)
        = r * (Real.log (S / e) * Real.log (S / c0 ^ 2)) := by ring
      _ ≤ r * ((2 * L) * (2 * L)) := mul_le_mul_of_nonneg_left h1 hr0
      _ = 4 * (r * L ^ 2) := by ring
  have e1 : 1 / (4 * γ) = ε / 4 := by rw [hεdef]; field_simp
  have e2 : 6 * L ^ 2 / γ * r = 6 * (ε * (r * L ^ 2)) := by rw [hεdef]; field_simp
  have e3 : γ * e = ε := by rw [hedef, hεdef]; field_simp
  have hfin : 1 / (4 * γ) * (1 + ∫ z, J2 z ∂μ) ≤ ε / 4 + ε * (r * L ^ 2) := by
    rw [e1]
    calc ε / 4 * (1 + ∫ z, J2 z ∂μ) ≤ ε / 4 * (1 + 4 * (r * L ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 4 + ε * (r * L ^ 2) := by ring
  have hrL : 1 ≤ r * L ^ 2 := by
    have : (1:ℝ) ≤ L ^ 2 := by nlinarith only [hL1]
    nlinarith only [this, hr1]
  have hP1 : ε ≤ ε * (r * L ^ 2) := by
    calc ε = ε * 1 := (mul_one ε).symm
      _ ≤ ε * (r * L ^ 2) := mul_le_mul_of_nonneg_left hrL hε.le
  have hc0le : c0 ≤ Δ + ε := max_le (by linarith) (by linarith)
  rw [hint_X, e2]
  rw [hgval] at hmono
  rw [hint_m] at *
  have hg : γ * (∫ z, m2 z ∂μ + e) = γ * ∫ z, m2 z ∂μ + ε := by rw [mul_add, e3]
  linarith only [hmono, hg, hfin, hP1, hc0le, hΔ, hε]

theorem solution {Z A : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSpace A]
    (μ : RadonLaw Z) (F : Set (A → ℝ)) (R : ℝ) (hR : 0 ≤ R)
    (hF : ∀ f ∈ F, ∀ a, |f a| ≤ R)
    (fz : Z → A → ℝ) (hfz : ∀ z, fz z ∈ F) (a : Z → A) (ha : Measurable a)
    (hsections : ∀ f ∈ F, MeasureTheory.AEStronglyMeasurable (fun z => (f (a z)) ^ 2) μ.val)
    (hdiag : MeasureTheory.AEStronglyMeasurable (fun z => |fz z (a z)|) μ.val)
    (hcross : MeasureTheory.AEStronglyMeasurable (fun zz : Z × Z => (fz zz.1 (a zz.2)) ^ 2)
      (μ.val.prod μ.val))
    (hevents : ∀ d s : ℝ, 0 < d → 0 < s → MeasureTheory.NullMeasurableSet
      (a ⁻¹' disagreementEvent μ.val a F d s) μ.val)
    (γ : ℝ) (hγ : 0 < γ) :
    ((∫ z, |fz z (a z)| ∂μ.val : ℝ) : EReal) ≤
      (⨅ Δ : {x : ℝ // 0 < x}, ((2 * Δ.val : ℝ) : EReal) +
        ((6 * Real.log (max (R * γ) (Real.exp 1)) ^ 2 / γ : ℝ) : EReal) *
          disagreementCoeff μ.val a F Δ.val γ⁻¹) +
      ((γ * (∫ z, (∫ z', (fz z (a z')) ^ 2 ∂μ.val) ∂μ.val) : ℝ) : EReal) := by
  set L := Real.log (max (R * γ) (Real.exp 1)) with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef]
    exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) (le_max_right _ _))).mpr (le_max_right _ _)
  have hc : 0 < 6 * L ^ 2 / γ := by
    have : 0 < L := by linarith
    positivity
  set I := ∫ z, |fz z (a z)| ∂μ.val with hI
  set Q := ∫ z, (∫ z', (fz z (a z')) ^ 2 ∂μ.val) ∂μ.val with hQ
  have key : ∀ Δ : {x : ℝ // 0 < x}, ((I - γ * Q : ℝ) : EReal) ≤
      ((2 * Δ.val : ℝ) : EReal) + ((6 * L ^ 2 / γ : ℝ) : EReal) *
          disagreementCoeff μ.val a F Δ.val γ⁻¹ := by
    intro Δ
    generalize hθ : disagreementCoeff μ.val a F Δ.val γ⁻¹ = θ
    induction θ using EReal.rec with
    | bot =>
      exfalso
      have h1 : (1 : EReal) ≤ disagreementCoeff μ.val a F Δ.val γ⁻¹ := le_max_left _ _
      rw [hθ] at h1
      have h1' : ((1:ℝ) : EReal) ≤ ⊥ := by simpa using h1
      exact EReal.coe_ne_bot _ (le_bot_iff.mp h1')
    | top =>
      rw [EReal.coe_mul_top_of_pos hc, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
    | coe r =>
      have h1 : (1 : EReal) ≤ disagreementCoeff μ.val a F Δ.val γ⁻¹ := le_max_left _ _
      rw [hθ] at h1
      have hr1 : 1 ≤ r := by exact_mod_cast h1
      have hr : ∀ d s : ℝ, Δ.val ≤ d → γ⁻¹ ≤ s →
          d ^ 2 / s ^ 2 * pullbackProb μ.val a (disagreementEvent μ.val a F d s) ≤ r := by
        intro d s hd hs
        have h2 : (((d ^ 2 / s ^ 2 * pullbackProb μ.val a (disagreementEvent μ.val a F d s) : ℝ)) : EReal)
            ≤ sSup {x : EReal | ∃ d s : ℝ, Δ.val ≤ d ∧ γ⁻¹ ≤ s ∧
              x = ((d ^ 2 / s ^ 2 * pullbackProb μ.val a (disagreementEvent μ.val a F d s) : ℝ) : EReal)} :=
          le_sSup ⟨d, s, hd, hs, rfl⟩
        have h3 : sSup {x : EReal | ∃ d s : ℝ, Δ.val ≤ d ∧ γ⁻¹ ≤ s ∧
              x = ((d ^ 2 / s ^ 2 * pullbackProb μ.val a (disagreementEvent μ.val a F d s) : ℝ) : EReal)}
            ≤ disagreementCoeff μ.val a F Δ.val γ⁻¹ := le_max_right _ _
        rw [hθ] at h3
        exact_mod_cast le_trans h2 h3
      have hb := bridge μ.val F R hR hF fz hfz a hdiag hcross γ hγ Δ.val Δ.property r hr1 hr
      rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      exact hb
  have h2 : ((I - γ * Q : ℝ) : EReal) ≤ ⨅ Δ : {x : ℝ // 0 < x}, ((2 * Δ.val : ℝ) : EReal) +
        ((6 * L ^ 2 / γ : ℝ) : EReal) * disagreementCoeff μ.val a F Δ.val γ⁻¹ := le_iInf key
  calc (I : EReal) = ((I - γ * Q : ℝ) : EReal) + ((γ * Q : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring
    _ ≤ _ := add_le_add h2 le_rfl
