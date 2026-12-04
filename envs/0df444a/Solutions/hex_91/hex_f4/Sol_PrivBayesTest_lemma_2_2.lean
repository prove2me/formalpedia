-- Prove2me | solution 1 for PrivBayesTest.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:09:12.121097+00:00
-- url     : https://prove2.me/submissions/ed93b1f3-69d1-43c1-8588-4a3208e47c34

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_84.hex_1a.Def_PrivBayesTest_outLaw
import Theorems.hex_07.hex_5c.Thm_PrivBayesTest_lemma_B_1

section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace PrivBayesTest.Dev.KL

lemma integrable_of_bdd {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ) (hg : Measurable g) (hb : ∃ C : ℝ, ∀ x, |g x| ≤ C) : Integrable g μ := by
  obtain ⟨C, hC⟩ := hb
  exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

lemma integrable_exp_of_bdd {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (g : X → ℝ) (hg : Measurable g) (hb : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    Integrable (fun x => Real.exp (g x)) μ := by
  obtain ⟨C, hC⟩ := hb
  refine integrable_of_bdd μ _ hg.exp ⟨Real.exp C, fun x => ?_⟩
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC x))

/-- Jensen for exp. -/
lemma integral_le_log_integral_exp {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (g : X → ℝ) (hg : Measurable g) (hb : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    ∫ x, g x ∂μ ≤ Real.log (∫ x, Real.exp (g x) ∂μ) := by
  have hi := integrable_of_bdd μ g hg hb
  have he := integrable_exp_of_bdd μ g hg hb
  set c := ∫ x, g x ∂μ with hc
  have h1 : ∫ x, Real.exp c * (g x - c + 1) ∂μ ≤ ∫ x, Real.exp (g x) ∂μ := by
    refine integral_mono (((hi.sub (integrable_const _)).add (integrable_const _)).const_mul _) he
      fun x => ?_
    have := Real.add_one_le_exp (g x - c)
    have h2 : Real.exp (g x) = Real.exp c * Real.exp (g x - c) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have h3 : ∫ x, Real.exp c * (g x - c + 1) ∂μ = Real.exp c := by
    rw [integral_const_mul, integral_add (f := fun x => g x - c) (hi.sub (integrable_const _))
      (integrable_const _), integral_sub hi (integrable_const _)]
    simp [← hc]
  rw [h3] at h1
  rw [Real.le_log_iff_exp_le (integral_exp_pos he)]
  exact h1

/-- Donsker–Varadhan, the easy inequality. -/
lemma dv_le {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (g : X → ℝ) (hg : Measurable g) (hb : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (h : klDiv μ ν ≠ ⊤) :
    ∫ x, g x ∂μ - Real.log (∫ x, Real.exp (g x) ∂ν) ≤ (klDiv μ ν).toReal := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.1 h
  have hi := integrable_of_bdd μ g hg hb
  have he := integrable_exp_of_bdd ν g hg hb
  haveI := isProbabilityMeasure_tilted (μ := ν) he
  have hac' : μ ≪ ν.tilted g := hac.trans (absolutelyContinuous_tilted he)
  have h1 := integral_llr_tilted_right hac hi he hint
  have h2 : 0 ≤ ∫ x, llr μ (ν.tilted g) x ∂μ := by
    rw [← toReal_klDiv_of_measure_eq hac' (by simp)]
    exact ENNReal.toReal_nonneg
  rw [toReal_klDiv_of_measure_eq hac (by simp)]
  linarith

lemma clip_nonneg (r : ℝ) (hr : 0 < r) (n : ℝ) (hn1 : 1 ≤ n) :
    0 ≤ r * max (-n) (min n (Real.log r)) + 1 - r := by
  have hn : 0 ≤ n := by linarith
  rcases le_total (Real.log r) (-n) with h1 | h1
  · rw [min_eq_right (h1.trans (by linarith)), max_eq_left h1]
    have h2 : r ≤ Real.exp (-n) := (Real.log_le_iff_le_exp hr).1 h1
    have h3 : (n + 1) * Real.exp (-n) ≤ 1 := by
      have := Real.add_one_le_exp n
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact this
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ n + 1 by linarith)]
  · rcases le_total (Real.log r) n with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]
      have := InformationTheory.klFun_nonneg hr.le
      unfold InformationTheory.klFun at this
      linarith
    · rw [min_eq_left h2, max_eq_right (by linarith)]
      have h3 : Real.exp n ≤ r := (Real.le_log_iff_exp_le hr).1 h2
      have h4 : n + 1 ≤ r := (Real.add_one_le_exp n).trans h3
      nlinarith

/-- Donsker–Varadhan, the converse. -/
lemma kl_le_of_dv {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (M : ℝ)
    (h : ∀ g : X → ℝ, Measurable g → (∃ C : ℝ, ∀ x, |g x| ≤ C) →
      ∫ x, g x ∂μ - Real.log (∫ x, Real.exp (g x) ∂ν) ≤ M) :
    klDiv μ ν ≤ ENNReal.ofReal M := by
  have hac : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    by_contra hne
    have hpos : 0 < μ.real s := by
      rw [measureReal_def]; exact ENNReal.toReal_pos hne (measure_ne_top _ _)
    set c : ℝ := (|M| + 1) / μ.real s with hc
    have hc0 : 0 ≤ c := by positivity
    have := h (s.indicator (fun _ => c)) (measurable_const.indicator hs) ⟨c, fun x => by
      by_cases hx : x ∈ s
      · simp [hx, abs_of_nonneg hc0]
      · simp [hx, hc0]⟩
    have e1 : ∫ x, s.indicator (fun _ => c) x ∂μ = |M| + 1 := by
      rw [integral_indicator_const _ hs, smul_eq_mul, hc]
      field_simp
    have e2 : ∫ x, Real.exp (s.indicator (fun _ => c) x) ∂ν = 1 := by
      have : (fun x => Real.exp (s.indicator (fun _ => c) x)) =ᵐ[ν] fun _ => 1 := by
        have : ∀ᵐ x ∂ν, x ∉ s := measure_eq_zero_iff_ae_notMem.1 h0
        filter_upwards [this] with x hx
        simp [hx]
      rw [integral_congr_ae this]; simp
    rw [e1, e2, Real.log_one] at this
    linarith [le_abs_self M]
  set r : X → ℝ := fun x => (μ.rnDeriv ν x).toReal with hr
  have hrm : Measurable r := (Measure.measurable_rnDeriv _ _).ennreal_toReal
  have hr0 : ∀ x, 0 ≤ r x := fun x => ENNReal.toReal_nonneg
  have hri : Integrable r ν := Measure.integrable_toReal_rnDeriv
  have hr1 : ∫ x, r x ∂ν = 1 := by
    rw [hr, Measure.integral_toReal_rnDeriv hac]; simp
  let g : ℕ → X → ℝ := fun n x =>
    if r x = 0 then -((n : ℝ) + 1) else max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (Real.log (r x)))
  have hgm : ∀ n, Measurable (g n) := fun n =>
    Measurable.ite (hrm (measurableSet_singleton 0)) measurable_const
      (measurable_const.max (measurable_const.min (Real.measurable_log.comp hrm)))
  have hgb : ∀ n x, |g n x| ≤ (n : ℝ) + 1 := by
    intro n x
    have hn : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    simp only [g]
    split_ifs
    · rw [abs_neg, abs_of_nonneg hn]
    · rw [abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hexp : ∀ n x, Real.exp (g n x) ≤ r x + Real.exp (-((n : ℝ) + 1)) := by
    intro n x
    simp only [g]
    split_ifs with h0
    · rw [h0]; simp
    · have hpos : 0 < r x := lt_of_le_of_ne (hr0 x) (Ne.symm h0)
      rcases le_total (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) (Real.log (r x))) with h1 | h1
      · rw [max_eq_right h1]
        have : Real.exp (min ((n : ℝ) + 1) (Real.log (r x))) ≤ r x :=
          (Real.exp_le_exp.2 (min_le_right _ _)).trans_eq (Real.exp_log hpos)
        linarith [Real.exp_pos (-((n : ℝ) + 1))]
      · rw [max_eq_left h1]
        linarith
  have hbound : ∀ n : ℕ, ∫ x, g n x ∂μ ≤ M + Real.exp (-((n : ℝ) + 1)) := by
    intro n
    have h1 := h (g n) (hgm n) ⟨(n : ℝ) + 1, hgb n⟩
    have he := integrable_exp_of_bdd ν (g n) (hgm n) ⟨(n : ℝ) + 1, hgb n⟩
    have h2 : ∫ x, Real.exp (g n x) ∂ν ≤ 1 + Real.exp (-((n : ℝ) + 1)) := by
      refine (integral_mono he (hri.add (integrable_const _)) (hexp n)).trans_eq ?_
      simp only [Pi.add_apply]
      rw [integral_add hri (integrable_const _), hr1]; simp
    have h3 : Real.log (∫ x, Real.exp (g n x) ∂ν) ≤ Real.exp (-((n : ℝ) + 1)) := by
      refine (Real.log_le_sub_one_of_pos (integral_exp_pos he)).trans ?_
      linarith
    linarith
  let F : ℕ → X → ℝ := fun n x => r x * g n x + 1 - r x
  have hFm : ∀ n, Measurable (F n) := fun n => ((hrm.mul (hgm n)).add_const 1).sub hrm
  have hF0 : ∀ n x, 0 ≤ F n x := by
    intro n x
    simp only [F, g]
    split_ifs with h0
    · rw [h0]; simp
    · exact clip_nonneg (r x) (lt_of_le_of_ne (hr0 x) (Ne.symm h0)) ((n : ℝ) + 1)
        (by have : (0:ℝ) ≤ n := Nat.cast_nonneg _; linarith)
  have hFi : ∀ n, Integrable (fun x => r x * g n x) ν := by
    intro n
    refine hri.mul_bdd (c := (n : ℝ) + 1) (hgm n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]; exact hgb n x
  have hFint : ∀ n, ∫⁻ x, ENNReal.ofReal (F n x) ∂ν ≤ ENNReal.ofReal (M + Real.exp (-((n : ℝ) + 1))) := by
    intro n
    have hi : Integrable (F n) ν := ((hFi n).add (integrable_const _)).sub hri
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hF0 n))]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∫ x, F n x ∂ν = ∫ x, r x * g n x ∂ν := by
      simp only [F]
      rw [integral_sub (f := fun x => r x * g n x + 1) ((hFi n).add (integrable_const _)) hri,
        integral_add (hFi n) (integrable_const _), hr1]
      simp
    have e2 : ∫ x, r x * g n x ∂ν = ∫ x, g n x ∂μ := by
      have := integral_rnDeriv_smul hac (f := g n)
      simpa only [smul_eq_mul] using this
    rw [e, e2]
    exact hbound n
  have hlim : ∀ x, Tendsto (fun n => ENNReal.ofReal (F n x)) atTop
      (𝓝 (ENNReal.ofReal (klFun (r x)))) := by
    intro x
    refine ENNReal.tendsto_ofReal ?_
    refine Tendsto.congr' (f₁ := fun _ : ℕ => klFun (r x)) ?_ tendsto_const_nhds
    by_cases h0 : r x = 0
    · exact Eventually.of_forall fun n => by simp [F, h0, klFun_zero]
    · have : ∀ᶠ n : ℕ in atTop, |Real.log (r x)| ≤ (n : ℝ) + 1 :=
        (tendsto_atTop_add_const_right atTop (1 : ℝ)
          (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop _
      filter_upwards [this] with n hn
      obtain ⟨h1, h2⟩ := abs_le.1 hn
      simp only [F, g, if_neg h0, min_eq_right h2, max_eq_right h1]
      unfold klFun
      ring
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hfatou : ∫⁻ x, ENNReal.ofReal (klFun (r x)) ∂ν
      ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂ν) atTop := by
    have := lintegral_liminf_le (μ := ν) (u := (atTop : Filter ℕ)) (f := fun (n : ℕ) x => ENNReal.ofReal (F n x))
      (fun n => (hFm n).ennreal_ofReal)
    refine le_trans (le_of_eq ?_) this
    exact lintegral_congr fun x => ((hlim x).liminf_eq).symm
  refine hfatou.trans ?_
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (M + Real.exp (-((n : ℝ) + 1)))) atTop
      (𝓝 (ENNReal.ofReal M)) := by
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) + 1))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ)
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa using this.const_add M
  rw [← ht.liminf_eq]
  exact liminf_le_liminf (Eventually.of_forall hFint)

lemma integral_comp_measure {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) [IsFiniteMeasure μ] (κ : Kernel A B) [IsMarkovKernel κ] (f : B → ℝ)
    (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂(κ x) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply] at hf ⊢
  rw [Kernel.integral_comp hf]
  simp

/-! ### Coupling -/

section Coupling

variable {X : Type*} [MeasurableSpace X]

def cfst : X ⊕ X × X → X := Sum.elim id Prod.fst
def csnd : X ⊕ X × X → X := Sum.elim id Prod.snd
def cflag : Set (X ⊕ X × X) := Set.range Sum.inr

lemma measurable_cfst : Measurable (cfst : X ⊕ X × X → X) :=
  measurable_fun_sum measurable_id measurable_fst

lemma measurable_csnd : Measurable (csnd : X ⊕ X × X → X) :=
  measurable_fun_sum measurable_id measurable_snd

lemma measurableSet_cflag : MeasurableSet (cflag : Set (X ⊕ X × X)) :=
  measurableSet_range_inr

lemma ceq_of_notMem (ω : X ⊕ X × X) (h : ω ∉ cflag) : cfst ω = csnd ω := by
  cases ω with
  | inl y => rfl
  | inr p => exact absurd ⟨p, rfl⟩ h

lemma exists_coupling (Q Q' : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    ∃ γ : Measure (X ⊕ X × X), IsProbabilityMeasure γ ∧ γ.map cfst = Q ∧ γ.map csnd = Q' ∧
      γ.real cflag = FoundationsRL.DECLower.tvDist Q Q' := by
  set ρ := Q + Q' with hρ
  set q := Q.rnDeriv ρ with hq
  set q' := Q'.rnDeriv ρ with hq'
  have hqm : Measurable q := Measure.measurable_rnDeriv _ _
  have hq'm : Measurable q' := Measure.measurable_rnDeriv _ _
  have hQρ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q'
  have hQ'ρ : Q' ≪ ρ := by
    rw [hρ, add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right Q
  set m := ρ.withDensity (fun x => min (q x) (q' x)) with hm
  set a := ρ.withDensity (fun x => q x - q' x) with ha
  set b := ρ.withDensity (fun x => q' x - q x) with hb
  have hmin : Measurable (fun x => min (q x) (q' x)) := hqm.min hq'm
  have hQ : Q = m + a := by
    rw [hm, ha, ← withDensity_add_left hmin]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq Q ρ hQρ]
    congr 1
    funext x
    simp only [Pi.add_apply, ← hq]
    rcases le_total (q x) (q' x) with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  have hQ' : Q' = m + b := by
    rw [hm, hb, ← withDensity_add_left hmin]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq Q' ρ hQ'ρ]
    congr 1
    funext x
    simp only [Pi.add_apply, ← hq']
    rcases le_total (q x) (q' x) with h | h
    · rw [min_eq_left h, add_tsub_cancel_of_le h]
    · rw [min_eq_right h, tsub_eq_zero_of_le h, add_zero]
  have hm1 : m Set.univ + a Set.univ = 1 := by
    rw [← Measure.add_apply, ← hQ, measure_univ]
  have hm2 : m Set.univ + b Set.univ = 1 := by
    rw [← Measure.add_apply, ← hQ', measure_univ]
  have hmt : m Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hm1 ▸ le_self_add)
  set t := a Set.univ with ht
  have hbt : b Set.univ = t := (ENNReal.add_right_inj hmt).1 (hm2.trans hm1.symm)
  have htt : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hm1 ▸ le_add_self)
  haveI : IsFiniteMeasure m := ⟨hmt.lt_top⟩
  haveI : IsFiniteMeasure a := ⟨htt.lt_top⟩
  haveI : IsFiniteMeasure b := ⟨hbt ▸ htt.lt_top⟩
  have hcancel : ∀ c : Measure X, c Set.univ = t → t⁻¹ • t • c = c := by
    intro c hc
    by_cases h0 : t = 0
    · have : c = 0 := Measure.measure_univ_eq_zero.1 (hc.trans h0)
      simp [this]
    · rw [smul_smul, ENNReal.inv_mul_cancel h0 htt, one_smul]
  set π := t⁻¹ • (a.prod b) with hπ
  set γ : Measure (X ⊕ X × X) := m.map Sum.inl + π.map Sum.inr with hγ
  have hfst : γ.map cfst = Q := by
    rw [hγ, Measure.map_add _ _ measurable_cfst, Measure.map_map measurable_cfst measurable_inl,
      Measure.map_map measurable_cfst measurable_inr]
    have e1 : (cfst ∘ Sum.inl : X → X) = id := rfl
    have e2 : (cfst ∘ Sum.inr : X × X → X) = Prod.fst := rfl
    rw [e1, e2, Measure.map_id, hπ, Measure.map_smul, Measure.map_fst_prod, hbt,
      hcancel a ht.symm, ← hQ]
  have hsnd : γ.map csnd = Q' := by
    rw [hγ, Measure.map_add _ _ measurable_csnd, Measure.map_map measurable_csnd measurable_inl,
      Measure.map_map measurable_csnd measurable_inr]
    have e1 : (csnd ∘ Sum.inl : X → X) = id := rfl
    have e2 : (csnd ∘ Sum.inr : X × X → X) = Prod.snd := rfl
    rw [e1, e2, Measure.map_id, hπ, Measure.map_smul, Measure.map_snd_prod, ← ht,
      hcancel b hbt, ← hQ']
  have hprob : IsProbabilityMeasure γ := by
    refine ⟨?_⟩
    have := congrArg (fun μ : Measure X => μ Set.univ) hfst
    simpa [Measure.map_apply measurable_cfst MeasurableSet.univ] using this
  refine ⟨γ, hprob, hfst, hsnd, ?_⟩
  have hflag : γ cflag = t := by
    rw [hγ, Measure.add_apply, Measure.map_apply measurable_inl measurableSet_cflag,
      Measure.map_apply measurable_inr measurableSet_cflag]
    have e1 : (Sum.inl ⁻¹' cflag : Set X) = ∅ := by
      ext x; simp [cflag]
    have e2 : (Sum.inr ⁻¹' cflag : Set (X × X)) = Set.univ := by
      ext x; simp [cflag]
    rw [e1, e2, measure_empty, zero_add, hπ, Measure.smul_apply, smul_eq_mul,
      ← Set.univ_prod_univ, Measure.prod_prod, hbt, ← ht]
    by_cases h0 : t = 0
    · simp [h0]
    · rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htt, one_mul]
  rw [measureReal_def, hflag]
  -- total variation
  have hdiff : ∀ s : Set X, (Q s).toReal - (Q' s).toReal = (a s).toReal - (b s).toReal := by
    intro s
    have h1 : Q s = m s + a s := by rw [← Measure.add_apply, ← hQ]
    have h2 : Q' s = m s + b s := by rw [← Measure.add_apply, ← hQ']
    rw [h1, h2, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hub : ∀ s : Set X, |(Q s).toReal - (Q' s).toReal| ≤ t.toReal := by
    intro s
    rw [hdiff, abs_le]
    have h1 : (a s).toReal ≤ t.toReal :=
      ENNReal.toReal_mono htt (ht ▸ measure_mono (Set.subset_univ _))
    have h2 : (b s).toReal ≤ t.toReal :=
      ENNReal.toReal_mono htt (hbt ▸ measure_mono (Set.subset_univ _))
    have h3 : 0 ≤ (a s).toReal := ENNReal.toReal_nonneg
    have h4 : 0 ≤ (b s).toReal := ENNReal.toReal_nonneg
    constructor <;> linarith
  set A : Set X := {x | q' x < q x} with hA
  have hAm : MeasurableSet A := measurableSet_lt hq'm hqm
  have hbA : b A = 0 := by
    rw [hb, withDensity_apply _ hAm]
    refine setLIntegral_eq_zero hAm fun x hx => ?_
    exact tsub_eq_zero_of_le (le_of_lt hx)
  have haA : a Aᶜ = 0 := by
    rw [ha, withDensity_apply _ hAm.compl]
    refine setLIntegral_eq_zero hAm.compl fun x hx => ?_
    exact tsub_eq_zero_of_le (not_lt.1 hx)
  have haA' : a A = t := by
    rw [ht, ← measure_add_measure_compl (μ := a) hAm, haA, add_zero]
  unfold FoundationsRL.DECLower.tvDist
  haveI : Nonempty {s : Set X // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine le_antisymm ?_ (ciSup_le fun s => hub s.1)
  refine le_ciSup_of_le ⟨t.toReal, ?_⟩ ⟨A, hAm⟩ ?_
  · rintro _ ⟨s, rfl⟩; exact hub s.1
  · simp only [hdiff, hbA, haA', ENNReal.toReal_zero, sub_zero]
    exact le_abs_self _

end Coupling

lemma tvDist_comm' {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    FoundationsRL.DECLower.tvDist μ ν = FoundationsRL.DECLower.tvDist ν μ := by
  unfold FoundationsRL.DECLower.tvDist
  simp only [abs_sub_comm]

lemma tvDist_nonneg' {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    0 ≤ FoundationsRL.DECLower.tvDist μ ν :=
  Real.iSup_nonneg fun _ => abs_nonneg _

end PrivBayesTest.Dev.KL
end

section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace PrivBayesTest.Dev.KL

/-- Tensorized Donsker–Varadhan. -/
lemma dv_pi {X : Type*} [MeasurableSpace X] (Q P : Measure X) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P] (h : klDiv Q P ≠ ⊤) (n : ℕ) :
    ∀ f : (Fin n → X) → ℝ, Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      ∫ x, f x ∂(Measure.pi fun _ => Q) ≤ (n : ℝ) * (klDiv Q P).toReal
        + Real.log (∫ x, Real.exp (f x) ∂(Measure.pi fun _ => P)) := by
  induction n with
  | zero =>
    intro f _ _
    have e : ∀ μ : Measure (Fin 0 → X), IsProbabilityMeasure μ → ∀ F : (Fin 0 → X) → ℝ,
        ∫ x, F x ∂μ = F default := by
      intro μ _ F
      have : F = fun _ => F default := funext fun x => by rw [Subsingleton.elim x default]
      conv_lhs => rw [this]
      simp
    rw [e _ inferInstance f, e _ inferInstance (fun x => Real.exp (f x))]
    simp
  | succ n ih =>
    intro f hf hb
    obtain ⟨C, hC⟩ := hb
    set c : X × (Fin n → X) → (Fin (n + 1) → X) :=
      fun p => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p with hc
    have hcm : Measurable c := (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
    have hsplit : ∀ (μ : Measure X) [IsProbabilityMeasure μ] (F : (Fin (n + 1) → X) → ℝ),
        Measurable F → (∃ C : ℝ, ∀ x, |F x| ≤ C) →
        ∫ x, F x ∂(Measure.pi fun _ => μ)
          = ∫ a, ∫ y, F (c (a, y)) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
      intro μ _ F hF hFb
      have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
      rw [← mp.integral_comp' F]
      obtain ⟨D, hD⟩ := hFb
      rw [integral_prod]
      exact integrable_of_bdd _ (fun p => F (c p)) (hF.comp hcm) ⟨D, fun p => hD _⟩
    set G : X → ℝ := fun a => ∫ y, Real.exp (f (c (a, y))) ∂(Measure.pi fun _ : Fin n => P) with hG
    set H : X → ℝ := fun a => Real.log (G a) with hH
    have hfc : ∀ a, Measurable (fun y => f (c (a, y))) := fun a =>
      hf.comp (hcm.comp measurable_prodMk_left)
    have hGm : Measurable G :=
      ((hf.comp hcm).exp.stronglyMeasurable.integral_prod_right'
        (ν := Measure.pi fun _ : Fin n => P)).measurable
    have hGb : ∀ a, Real.exp (-C) ≤ G a ∧ G a ≤ Real.exp C := by
      intro a
      have hi := integrable_exp_of_bdd (Measure.pi fun _ : Fin n => P) _ (hfc a)
        ⟨C, fun y => hC _⟩
      constructor
      · have := integral_mono (integrable_const (Real.exp (-C))) hi
          (fun y => Real.exp_le_exp.2 (abs_le.1 (hC (c (a, y)))).1)
        simpa using this
      · have := integral_mono hi (integrable_const (Real.exp C))
          (fun y => Real.exp_le_exp.2 (abs_le.1 (hC (c (a, y)))).2)
        simpa using this
    have hGpos : ∀ a, 0 < G a := fun a => (Real.exp_pos _).trans_le (hGb a).1
    have hHm : Measurable H := Real.measurable_log.comp hGm
    have hHb : ∀ a, |H a| ≤ C := by
      intro a
      rw [abs_le]
      constructor
      · exact (Real.le_log_iff_exp_le (hGpos a)).2 (hGb a).1
      · exact (Real.log_le_iff_le_exp (hGpos a)).2 (hGb a).2
    have hstep : ∀ a, ∫ y, f (c (a, y)) ∂(Measure.pi fun _ : Fin n => Q)
        ≤ (n : ℝ) * (klDiv Q P).toReal + H a := fun a =>
      ih _ (hfc a) ⟨C, fun y => hC _⟩
    have h1 := dv_le Q P H hHm ⟨C, hHb⟩ h
    have h2 : ∫ a, Real.exp (H a) ∂P = ∫ x, Real.exp (f x) ∂(Measure.pi fun _ => P) := by
      rw [hsplit P (fun x => Real.exp (f x)) hf.exp ⟨Real.exp C, fun x => by
        rw [abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 ((le_abs_self _).trans (hC x))⟩]
      exact integral_congr_ae (ae_of_all _ fun a => Real.exp_log (hGpos a))
    have h3 : ∫ x, f x ∂(Measure.pi fun _ => Q)
        ≤ (n : ℝ) * (klDiv Q P).toReal + ∫ a, H a ∂Q := by
      rw [hsplit Q f hf ⟨C, hC⟩]
      have hHi := integrable_of_bdd Q H hHm ⟨C, hHb⟩
      have hli : Integrable (fun a => ∫ y, f (c (a, y)) ∂(Measure.pi fun _ : Fin n => Q)) Q :=
        (integrable_of_bdd (Q.prod (Measure.pi fun _ : Fin n => Q)) (fun p => f (c p))
          (hf.comp hcm) ⟨C, fun p => hC _⟩).integral_prod_left
      refine (integral_mono hli ((integrable_const _).add hHi) hstep).trans_eq ?_
      simp only [Pi.add_apply]
      rw [integral_add (integrable_const _) hHi]
      simp
    rw [h2] at h1
    push_cast
    linarith

end PrivBayesTest.Dev.KL

namespace PrivBayesTest

open PrivBayesTest.Dev.KL

theorem chk_lemma_2_2 {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ε : ℝ) (hε : 0 < ε)
    (P Q Q' : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (n : ℕ) (hn : 0 < n) (κ : Kernel (Fin n → X) Y) [IsMarkovKernel κ]
    (hκ : PrivLearn.Generic.IsDP (fun z => κ z) ε) :
    InformationTheory.klDiv (outLaw κ Q) (outLaw κ P) ≤
      (n : ENNReal) * (InformationTheory.klDiv Q' P
        + ENNReal.ofReal (ε * FoundationsRL.DECLower.tvDist Q' Q)) := by
  by_cases htop : klDiv Q' P = ⊤
  · rw [htop, top_add, ENNReal.mul_top (by exact_mod_cast hn.ne')]
    exact le_top
  set K := (klDiv Q' P).toReal with hK
  set T := FoundationsRL.DECLower.tvDist Q' Q with hT
  have hT0 : 0 ≤ T := tvDist_nonneg' _ _
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hrhs : (n : ENNReal) * (klDiv Q' P + ENNReal.ofReal (ε * T))
      = ENNReal.ofReal ((n : ℝ) * (K + ε * T)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_add hK0 (mul_nonneg hε.le hT0), hK, ENNReal.ofReal_toReal htop]
  rw [hrhs]
  unfold outLaw
  refine kl_le_of_dv _ _ _ fun g hg hgb => ?_
  obtain ⟨C, hC⟩ := hgb
  set F : (Fin n → X) → ℝ := fun x => ∫ y, g y ∂(κ x) with hF
  set G : (Fin n → X) → ℝ := fun x => ∫ y, Real.exp (g y) ∂(κ x) with hG
  have hFm : Measurable F := (hg.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hGm : Measurable G := (hg.exp.stronglyMeasurable.integral_kernel (κ := κ)).measurable
  have hexpi : ∀ x, Integrable (fun y => Real.exp (g y)) (κ x) := fun x =>
    integrable_exp_of_bdd _ g hg ⟨C, hC⟩
  have hGb : ∀ x, Real.exp (-C) ≤ G x ∧ G x ≤ Real.exp C := by
    intro x
    constructor
    · have := integral_mono (integrable_const (Real.exp (-C))) (hexpi x)
        (fun y => Real.exp_le_exp.2 (abs_le.1 (hC y)).1)
      simpa using this
    · have := integral_mono (hexpi x) (integrable_const (Real.exp C))
        (fun y => Real.exp_le_exp.2 (abs_le.1 (hC y)).2)
      simpa using this
  have hGpos : ∀ x, 0 < G x := fun x => (Real.exp_pos _).trans_le (hGb x).1
  set H : (Fin n → X) → ℝ := fun x => Real.log (G x) with hH
  have hHm : Measurable H := Real.measurable_log.comp hGm
  have hHb : ∀ x, |H x| ≤ C := by
    intro x
    rw [abs_le]
    exact ⟨(Real.le_log_iff_exp_le (hGpos x)).2 (hGb x).1,
      (Real.log_le_iff_le_exp (hGpos x)).2 (hGb x).2⟩
  have hFb : ∀ x, |F x| ≤ C := by
    intro x
    have := norm_integral_le_of_norm_le_const (μ := κ x) (f := g) (C := C)
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hC y)
    simpa using this
  -- the output integrals
  have e1 : ∫ y, g y ∂(κ ∘ₘ Measure.pi (fun _ : Fin n => Q))
      = ∫ x, F x ∂(Measure.pi fun _ : Fin n => Q) :=
    integral_comp_measure _ _ _ (integrable_of_bdd _ g hg ⟨C, hC⟩)
  have e2 : ∫ y, Real.exp (g y) ∂(κ ∘ₘ Measure.pi (fun _ : Fin n => P))
      = ∫ x, G x ∂(Measure.pi fun _ : Fin n => P) :=
    integral_comp_measure _ _ _ (integrable_exp_of_bdd _ g hg ⟨C, hC⟩)
  rw [e1, e2]
  -- coupling
  obtain ⟨γ, hγ, hfst, hsnd, hflag⟩ := exists_coupling Q Q'
  rw [tvDist_comm', ← hT] at hflag
  have mp1 : MeasurePreserving (fun (z : Fin n → X ⊕ X × X) i => cfst (z i))
      (Measure.pi fun _ => γ) (Measure.pi fun _ => Q) :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_cfst, hfst⟩
  have mp2 : MeasurePreserving (fun (z : Fin n → X ⊕ X × X) i => csnd (z i))
      (Measure.pi fun _ => γ) (Measure.pi fun _ => Q') :=
    measurePreserving_pi _ _ fun _ => ⟨measurable_csnd, hsnd⟩
  set I : X ⊕ X × X → ℝ := cflag.indicator (fun _ => 1) with hI
  have hIm : Measurable I := measurable_const.indicator measurableSet_cflag
  have hIb : ∀ ω, |I ω| ≤ 1 := by
    intro ω
    by_cases h : ω ∈ cflag <;> simp [hI, h]
  have hpt : ∀ z : Fin n → X ⊕ X × X,
      F (fun i => cfst (z i)) ≤ H (fun i => csnd (z i)) + ε * ∑ i, I (z i) := by
    intro z
    set x : Fin n → X := fun i => cfst (z i) with hx
    set x' : Fin n → X := fun i => csnd (z i) with hx'
    set k := {i : Fin n | x i ≠ x' i}.ncard with hk
    have hkle : (k : ℝ) ≤ ∑ i, I (z i) := by
      classical
      have : k = (Finset.univ.filter fun i => x i ≠ x' i).card := by
        rw [hk, ← Set.ncard_coe_finset]; congr 1; ext; simp
      rw [this, Finset.card_filter]
      push_cast
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · have : z i ∈ cflag := by
          by_contra hc
          exact h (ceq_of_notMem _ hc)
        simp [hI, this]
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hgp := (lemma_B_1 (fun z => κ z) ε hε hκ k x x' hk.ge).1
    have hle : κ x ≤ ENNReal.ofReal (Real.exp (k * ε)) • κ x' :=
      Measure.le_iff.2 fun S hS => by
        rw [Measure.smul_apply, smul_eq_mul]; exact hgp S hS
    have hGG : G x ≤ Real.exp (k * ε) * G x' := by
      have := integral_mono_measure hle (ae_of_all _ fun y => (Real.exp_pos (g y)).le)
        ((hexpi x').smul_measure ENNReal.ofReal_ne_top)
      rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul] at this
      exact this
    have hJ := integral_le_log_integral_exp (κ x) g hg ⟨C, hC⟩
    have hlog : H x ≤ k * ε + H x' := by
      have := Real.log_le_log (hGpos x) hGG
      rwa [Real.log_mul (Real.exp_pos _).ne' (hGpos x').ne', Real.log_exp] at this
    have : (k : ℝ) * ε ≤ ε * ∑ i, I (z i) := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left hkle hε.le
    calc F x ≤ H x := hJ
      _ ≤ k * ε + H x' := hlog
      _ ≤ H x' + ε * ∑ i, I (z i) := by linarith
  have hIi : ∀ i : Fin n, Integrable (fun z : Fin n → X ⊕ X × X => I (z i))
      (Measure.pi fun _ => γ) := fun i =>
    integrable_of_bdd _ _ (hIm.comp (measurable_pi_apply i)) ⟨1, fun z => hIb _⟩
  have hsumI : ∫ z, ∑ i : Fin n, I (z i) ∂(Measure.pi fun _ : Fin n => γ) = n * T := by
    rw [integral_finsetSum _ (fun i _ => hIi i)]
    have : ∀ i : Fin n, ∫ z, I (z i) ∂(Measure.pi fun _ : Fin n => γ) = T := by
      intro i
      rw [integral_comp_eval (μ := fun _ : Fin n => γ) (i := i) hIm.aestronglyMeasurable,
        hI, integral_indicator_const _ measurableSet_cflag, smul_eq_mul, mul_one, hflag]
    simp [this]
  have hFi : Integrable (fun z : Fin n → X ⊕ X × X => F (fun i => cfst (z i)))
      (Measure.pi fun _ => γ) :=
    integrable_of_bdd _ _ (hFm.comp mp1.measurable) ⟨C, fun z => hFb _⟩
  have hHi : Integrable (fun z : Fin n → X ⊕ X × X => H (fun i => csnd (z i)))
      (Measure.pi fun _ => γ) :=
    integrable_of_bdd _ _ (hHm.comp mp2.measurable) ⟨C, fun z => hHb _⟩
  have hSi : Integrable (fun z : Fin n → X ⊕ X × X => ε * ∑ i, I (z i))
      (Measure.pi fun _ => γ) :=
    (integrable_finsetSum _ fun i _ => hIi i).const_mul _
  have hint := integral_mono (g := fun z => H (fun i => csnd (z i)) + ε * ∑ i, I (z i))
    hFi (hHi.add hSi) hpt
  rw [integral_add hHi hSi, integral_const_mul, hsumI] at hint
  have c1 : ∫ z, F (fun i => cfst (z i)) ∂(Measure.pi fun _ : Fin n => γ)
      = ∫ x, F x ∂(Measure.pi fun _ : Fin n => Q) := by
    rw [← mp1.map_eq, integral_map mp1.measurable.aemeasurable hFm.aestronglyMeasurable]
  have c2 : ∫ z, H (fun i => csnd (z i)) ∂(Measure.pi fun _ : Fin n => γ)
      = ∫ x, H x ∂(Measure.pi fun _ : Fin n => Q') := by
    rw [← mp2.map_eq, integral_map mp2.measurable.aemeasurable hHm.aestronglyMeasurable]
  rw [c1, c2] at hint
  have hdv := dv_pi Q' P htop n H hHm ⟨C, hHb⟩
  have e3 : ∫ x, Real.exp (H x) ∂(Measure.pi fun _ : Fin n => P)
      = ∫ x, G x ∂(Measure.pi fun _ : Fin n => P) :=
    integral_congr_ae (ae_of_all _ fun x => Real.exp_log (hGpos x))
  rw [e3, ← hK] at hdv
  have : (n : ℝ) * (K + ε * T) = n * K + ε * (n * T) := by ring
  linarith

end PrivBayesTest
end

theorem solution : type_of% @PrivBayesTest.chk_lemma_2_2 := @PrivBayesTest.chk_lemma_2_2
