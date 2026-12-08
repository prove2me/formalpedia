-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_cash_predecessor_path_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:23:08.926505+00:00
-- url     : https://prove2.me/submissions/910b486e-6c43-4531-a249-c2353677e7eb

import Theorems.hex_97.hex_18.Thm_LoeffenRenaud2010_Bridges_actual_cash_predecessor_sandwich
import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology BigOperators
set_option autoImplicit false

private theorem localStrictPrefixLimit (μ : Measure ℝ) (f : ℝ → ℝ) (s T : ℝ)
    (hs : 0 < s) (hT : s ≤ T) (hI : IntegrableOn f (Icc 0 T) μ)
    (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (haS : ∀ n, a n < s)
    (ha : Tendsto a atTop (𝓝 s)) :
    Tendsto (fun n => ∫ t in Icc 0 (a n), f t ∂μ) atTop
      (𝓝 (∫ t in Ico 0 s, f t ∂μ)) := by
  let ν := μ.restrict (Icc 0 T)
  let F := fun n t => (Icc 0 (a n)).indicator f t
  let G := fun t => (Ico 0 s).indicator f t
  have H (t : ℝ) : Tendsto (fun n => F n t) atTop (𝓝 (G t)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases h : t ∈ Ico 0 s
    · have hEventually : ∀ᶠ n in atTop, t < a n := ha.eventually (lt_mem_nhds h.2)
      filter_upwards [hEventually] with n hn
      change G t = F n t
      simp only [F,G,indicator_of_mem h,indicator_of_mem (show t ∈ Icc 0 (a n) from ⟨h.1,hn.le⟩)]
    · refine Eventually.of_forall (fun n => ?_)
      change G t = F n t
      have hh : t ∉ Icc 0 (a n) := fun hn => h ⟨hn.1,hn.2.trans_lt (haS n)⟩
      simp only [F,G,indicator_of_notMem h,indicator_of_notMem hh]
  have hDCT : Tendsto (fun n => ∫ t, F n t ∂ν) atTop (𝓝 (∫ t, G t ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun t => ‖f t‖)
      (fun n => (hI.indicator measurableSet_Icc).aestronglyMeasurable) hI.norm
      (fun n => ae_of_all _ (fun t => by
        by_cases ht : t ∈ Icc 0 (a n)
        · simp [F,ht]
        · simp [F,ht])) (ae_of_all _ H)
  have he (n : ℕ) : (∫ t, F n t ∂ν) = ∫ t in Icc 0 (a n), f t ∂μ := by
    rw [show F n = (Icc 0 (a n)).indicator f from rfl,integral_indicator measurableSet_Icc]
    change (∫ t, f t ∂(ν.restrict (Icc 0 (a n)))) = _
    rw [Measure.restrict_restrict_of_subset (Icc_subset_Icc le_rfl ((haS n).le.trans hT))]
  have hg : (∫ t, G t ∂ν) = ∫ t in Ico 0 s, f t ∂μ := by
    rw [show G = (Ico 0 s).indicator f from rfl,integral_indicator measurableSet_Ico]
    change (∫ t, f t ∂(ν.restrict (Ico 0 s))) = _
    rw [Measure.restrict_restrict_of_subset (show Ico (0:ℝ) s ⊆ Icc (0:ℝ) T from fun t ht => ⟨ht.1,ht.2.le.trans hT⟩)]
  simpa only [he,hg] using hDCT

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (x q : ℝ) (hq : 0 ≤ q) (hD : IsDividendStrategy 𝓕 D) (w : Ω)
    (s : ℝ≥0) (hs : 0 < s) (hR : (s:ℝ≥0∞) ≤ ruinTime X x D w)
    (u : ℕ → ℕ → ℝ≥0) (hu : ∀ n, Monotone (u n)) (hu0 : ∀ n, u n 0 = 0)
    (k : ℕ → ℕ) (hk : ∀ n, u n (k n) < s)
    (hK : Tendsto (fun n => (u n (k n):ℝ)) atTop (𝓝 (s:ℝ)))
    (d : ℕ → ℝ) (hd0 : ∀ n, 0 ≤ d n) (hd : Tendsto d atTop (𝓝 0))
    (hstep : ∀ n i, i < k n → (u n (i+1):ℝ)-(u n i:ℝ) ≤ d n) :
    Tendsto (fun n => rightLimit D 0 w+∑ i ∈ Finset.range (k n),
      Real.exp (-q*(u n (i+1):ℝ))*(rightLimit D (u n (i+1)) w-rightLimit D (u n i) w))
      atTop (𝓝 ((∫⁻ t in paymentTimes (ruinTime X x D w) ∩
        {t | t < (s:ℝ) ∨ t=0}, ENNReal.ofReal (Real.exp (-(q*t))) ∂(dividendMeasure D w)).toReal)) := by
  let μ := dividendMeasure D w
  let f := fun t => Real.exp (-q*t)
  let a := fun n => (u n (k n):ℝ)
  let C := fun n => ∫ t in Icc (0:ℝ) (a n), f t ∂μ
  let V := ∫ t in Ico (0:ℝ) (s:ℝ), f t ∂μ
  have hm : μ (Icc (0:ℝ) (s:ℝ)) < ⊤ := by
    change dividendMeasure D w (Icc (0:ℝ) (s:ℝ)) < ⊤
    rw [avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit D hD w]
    exact ENNReal.ofReal_lt_top
  have hi : IntegrableOn f (Icc (0:ℝ) (s:ℝ)) μ := by
    refine (integrableOn_const (C := (1:ℝ)) hm.ne).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := μ) measurableSet_Icc] with t ht
    dsimp [f]
    rw [abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) ht.1
  have he (A : Set ℝ) (hA : A ⊆ Icc (0:ℝ) (s:ℝ)) :
      (∫⁻ t in A, ENNReal.ofReal (f t) ∂μ).toReal = ∫ t in A, f t ∂μ := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set hA)
      (ae_of_all _ (fun t => Real.exp_nonneg _)),
      ENNReal.toReal_ofReal (integral_nonneg (fun t => Real.exp_nonneg _))]
  have hCl : Tendsto C atTop (𝓝 V) := by
    exact localStrictPrefixLimit μ f s s
      (by exact_mod_cast hs) le_rfl hi a (fun n => NNReal.coe_nonneg _)
      (fun n => by exact_mod_cast hk n) hK
  have hDl : Tendsto (fun n => Real.exp (-q*d n)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp (hd.const_mul (-q))
  have hsand (n : ℕ) :=
    LoeffenRenaud2010.Bridges.actual_cash_predecessor_sandwich D hD w q (d n) hq
      (hd0 n) (u n) (hu n) (hu0 n) (k n) (hstep n)
  have hCeq (n : ℕ) : (∫⁻ t in Icc (0:ℝ) (u n (k n):ℝ),
        ENNReal.ofReal (Real.exp (-q*t)) ∂μ).toReal = C n :=
    he _ (Icc_subset_Icc le_rfl (NNReal.coe_le_coe.mpr (hk n).le))
  let G := fun n => rightLimit D 0 w+∑ i ∈ Finset.range (k n),
    Real.exp (-q*(u n (i+1):ℝ))*(rightLimit D (u n (i+1)) w-rightLimit D (u n i) w)
  have hLow (n : ℕ) : Real.exp (-q*d n)*C n ≤ G n := by
    have H := (hsand n).1
    rwa [hCeq n] at H
  have hUp (n : ℕ) : G n ≤ C n := by
    have H := (hsand n).2
    rwa [hCeq n] at H
  have hlim : Tendsto G atTop (𝓝 V) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa only [one_mul] using hDl.mul hCl) hCl hLow hUp
  have hRegion : paymentTimes (ruinTime X x D w) ∩ {t | t < (s:ℝ) ∨ t=0} = Ico 0 (s:ℝ) := by
    ext t
    change ((0 ≤ t ∧ (t=0 ∨ ENNReal.ofReal t < ruinTime X x D w)) ∧ _) ↔ _
    constructor
    · rintro ⟨⟨ht,_⟩,hl|rfl⟩
      · exact ⟨ht,hl⟩
      · exact ⟨le_rfl,by exact_mod_cast hs⟩
    · rintro ⟨ht,hl⟩
      have hh : ENNReal.ofReal t < (s:ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hs)).mpr hl
      exact ⟨⟨ht,Or.inr (hh.trans_le hR)⟩,Or.inl hl⟩
  rw [hRegion]
  have hEnd := he (Ico (0:ℝ) (s:ℝ)) (fun t ht => ⟨ht.1,ht.2.le⟩)
  dsimp [f,μ] at hEnd
  simp only [neg_mul] at hEnd
  rw [hEnd]
  simpa only [G,V,f,μ,neg_mul] using hlim
