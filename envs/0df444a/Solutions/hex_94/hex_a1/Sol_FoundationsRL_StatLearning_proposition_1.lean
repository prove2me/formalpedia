-- Prove2me | solution 1 for FoundationsRL.StatLearning.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:20:15.637199+00:00
-- url     : https://prove2.me/submissions/9fb2318b-5ed0-490e-ad6a-ea1eb7fb7d70

import Mathlib
import Definitions.hex_63.hex_c8.Def_FoundationsRL_StatLearning_excessLoss
import Definitions.hex_e1.hex_a1.Def_FoundationsRL_StatLearning_sqLoss
import Definitions.hex_20.hex_e5.Def_FoundationsRL_StatLearning_dataLaw
import Definitions.hex_69.hex_82.Def_FoundationsRL_StatLearning_IsERM
import Definitions.hex_3c.hex_40.Def_FoundationsRL_StatLearning_IsWellSpecified
open MeasureTheory ProbabilityTheory
universe u v w

namespace FoundationsRL.StatLearning.Prop1Aux

lemma gibbs_select {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Finset ι) (hF : F.Nonempty) (sel : Ω → ι) (hsel : ∀ ω, sel ω ∈ F)
    (U : Ω → ℝ) (V : ι → Ω → ℝ) (hUV : ∀ ω, U ω ≤ V (sel ω) ω)
    (hU : Integrable U μ) (hV : ∀ i ∈ F, Integrable (fun ω => Real.exp (V i ω)) μ)
    (B : ℝ) (hB : ∀ i ∈ F, ∫ ω, Real.exp (V i ω) ∂μ ≤ Real.exp B) :
    ∫ ω, U ω ∂μ ≤ Real.log (F.card : ℝ) + B := by
  set c := Real.log (F.card : ℝ) + B with hc
  have hcard : (0:ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hpt : ∀ ω, U ω ≤ Real.exp (-c) * ∑ i ∈ F, Real.exp (V i ω) + (c - 1) := by
    intro ω
    have h1 : U ω - c + 1 ≤ Real.exp (U ω - c) := Real.add_one_le_exp _
    have h2 : Real.exp (U ω - c) ≤ Real.exp (V (sel ω) ω - c) :=
      Real.exp_le_exp.2 (by linarith [hUV ω])
    have h3 : Real.exp (V (sel ω) ω) ≤ ∑ i ∈ F, Real.exp (V i ω) :=
      Finset.single_le_sum (f := fun i => Real.exp (V i ω)) (fun i _ => (Real.exp_pos _).le)
        (hsel ω)
    have h4 : Real.exp (V (sel ω) ω - c) = Real.exp (-c) * Real.exp (V (sel ω) ω) := by
      rw [← Real.exp_add]; ring_nf
    have h5 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (-c)).le
    linarith
  have hS : Integrable (fun ω => ∑ i ∈ F, Real.exp (V i ω)) μ := integrable_finsetSum F hV
  have hint : Integrable (fun ω => Real.exp (-c) * ∑ i ∈ F, Real.exp (V i ω) + (c - 1)) μ :=
    (hS.const_mul _).add (integrable_const _)
  have hfin : Real.exp (-c) * ((F.card : ℝ) * Real.exp B) = 1 := by
    rw [hc, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hcard]
    field_simp
  calc ∫ ω, U ω ∂μ ≤ ∫ ω, (Real.exp (-c) * ∑ i ∈ F, Real.exp (V i ω) + (c - 1)) ∂μ :=
        integral_mono hU hint hpt
    _ = Real.exp (-c) * ∑ i ∈ F, ∫ ω, Real.exp (V i ω) ∂μ + (c - 1) := by
        rw [integral_add (hS.const_mul _) (integrable_const _), integral_const_mul,
          integral_finsetSum F hV]
        simp
    _ ≤ Real.exp (-c) * ∑ i ∈ F, Real.exp B + (c - 1) := by
        gcongr with i hi; exact hB i hi
    _ = c := by
        rw [Finset.sum_const, nsmul_eq_mul, hfin]; ring

lemma integrable_comp_sel {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Finset ι) (sel : Ω → ι) (hsel : ∀ ω, sel ω ∈ F)
    (hmeas : ∀ i ∈ F, MeasurableSet {ω | sel ω = i}) (φ : ι → ℝ) :
    Integrable (fun ω => φ (sel ω)) μ := by
  classical
  have heq : (fun ω => φ (sel ω)) =
      fun ω => ∑ i ∈ F, Set.indicator {ω | sel ω = i} (fun _ => φ i) ω := by
    funext ω
    rw [Finset.sum_eq_single (sel ω)]
    · simp [Set.indicator]
    · intro i _ hi; simp [Set.indicator, Ne.symm hi]
    · intro h; exact absurd (hsel ω) h
  rw [heq]
  exact integrable_finsetSum F (fun i hi => (integrable_const (φ i)).indicator (hmeas i hi))

lemma exp_sum_facts {Z : Type*} [MeasurableSpace Z] (M : Measure Z) [IsProbabilityMeasure M]
    (T : ℕ) (g : Z → ℝ) (hg : Integrable (fun z => Real.exp (g z)) M) :
    Integrable (fun D : Fin T → Z => Real.exp (∑ i, g (D i))) (Measure.pi fun _ => M) ∧
    ∫ D, Real.exp (∑ i, g (D i)) ∂(Measure.pi fun _ : Fin T => M) =
      (∫ z, Real.exp (g z) ∂M) ^ T := by
  have h2 : ∫ D, Real.exp (∑ i, g (D i)) ∂(Measure.pi fun _ : Fin T => M) =
      (∫ z, Real.exp (g z) ∂M) ^ T := by
    simp_rw [Real.exp_sum]; rw [integral_fintype_prod_eq_pow (fun z => Real.exp (g z)), Fintype.card_fin]
  refine ⟨Integrable.of_integral_ne_zero ?_, h2⟩
  rw [h2]; exact pow_ne_zero _ (integral_exp_pos hg).ne'

lemma hoeffding_step {Z : Type*} [MeasurableSpace Z] (M : Measure Z) [IsProbabilityMeasure M]
    (X0 : Z → ℝ) (hX : Measurable X0) (c : ℝ) (hb : ∀ᵐ z ∂M, X0 z ∈ Set.Icc (-c) c) (t : ℝ) :
    Integrable (fun z => Real.exp (t * (X0 z - ∫ z', X0 z' ∂M))) M ∧
    ∫ z, Real.exp (t * (X0 z - ∫ z', X0 z' ∂M)) ∂M ≤ Real.exp (c ^ 2 * t ^ 2 / 2) := by
  have h := hasSubgaussianMGF_of_mem_Icc hX.aemeasurable hb
  refine ⟨h.integrable_exp_mul t, ?_⟩
  calc ∫ z, Real.exp (t * (X0 z - ∫ z', X0 z' ∂M)) ∂M
        = mgf (fun z => X0 z - ∫ z', X0 z' ∂M) M t := rfl
    _ ≤ _ := h.mgf_le t
    _ = _ := by
        congr 1
        push_cast
        rw [Real.norm_eq_abs, div_pow, sq_abs]; ring

lemma opt_lemma (E A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : ∀ η > 0, E ≤ A / η + η * B) :
    E ≤ 2 * Real.sqrt (A * B) := by
  rcases hA.eq_or_lt with hA0 | hApos
  · subst hA0
    by_contra hcon
    push Not at hcon
    have hE : 0 < E := lt_of_le_of_lt (by positivity) hcon
    have h1 := h (E / (2 * B + 1)) (by positivity)
    have h2 : E / (2 * B + 1) * B < E := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    simp only [zero_div, zero_add] at h1
    linarith
  rcases hB.eq_or_lt with hB0 | hBpos
  · subst hB0
    by_contra hcon
    push Not at hcon
    have hE : 0 < E := lt_of_le_of_lt (by positivity) hcon
    have h1 := h (2 * (A + 1) / E) (by positivity)
    have h2 : A / (2 * (A + 1) / E) < E := by
      rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    simp only [mul_zero, add_zero] at h1
    linarith
  · have h1 := h (Real.sqrt (A / B)) (Real.sqrt_pos.2 (div_pos hApos hBpos))
    have hsA := Real.sqrt_pos.2 hApos
    have hsB := Real.sqrt_pos.2 hBpos
    have e1 : A / Real.sqrt (A / B) = Real.sqrt (A * B) := by
      rw [Real.sqrt_div hApos.le, Real.sqrt_mul hApos.le]
      field_simp
      rw [Real.sq_sqrt hApos.le]
    have e2 : Real.sqrt (A / B) * B = Real.sqrt (A * B) := by
      rw [Real.sqrt_div hApos.le, Real.sqrt_mul hApos.le]
      field_simp
      rw [Real.sq_sqrt hBpos.le]
    linarith

lemma part1 {X : Type u} {Y : Type v} {Y' : Type w} [MeasurableSpace X] [MeasurableSpace Y]
    (M : Measure (X × Y)) [IsProbabilityMeasure M] (ℓ : Y' → Y → ℝ)
    (F : Finset (X → Y')) (hF : F.Nonempty)
    (hmeas : ∀ f ∈ F, Measurable fun z : X × Y => ℓ (f z.1) z.2)
    (a b : ℝ) (hbdd : ∀ f ∈ F, ∀ᵐ z ∂M, ℓ (f z.1) z.2 ∈ Set.Icc a b)
    (T : ℕ) (hT : 0 < T) (fhat : (Fin T → X × Y) → X → Y') (hfhat : IsERM ℓ F fhat) :
    ∫ D, excessLoss M ℓ F hF (fhat D) ∂(dataLaw M T) ≤
        16 * (b - a) * Real.sqrt (Real.log (F.card : ℝ) / (T : ℝ)) := by
  obtain ⟨fs, hfs, hfsmin⟩ := Finset.exists_mem_eq_inf' hF (popLoss M ℓ)
  have hab : a ≤ b := by
    obtain ⟨f0, hf0⟩ := hF
    obtain ⟨z, hz⟩ := (hbdd f0 hf0).exists
    exact hz.1.trans hz.2
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have hcard : (1:ℝ) ≤ F.card := by exact_mod_cast hF.card_pos
  have hlog : 0 ≤ Real.log (F.card : ℝ) := Real.log_nonneg hcard
  have : IsProbabilityMeasure (dataLaw M T) := by unfold dataLaw; infer_instance
  have hkey : ∀ η > 0, ∫ D, excessLoss M ℓ F hF (fhat D) ∂(dataLaw M T) ≤
      Real.log F.card / η + η * ((b - a) ^ 2 / (2 * T)) := by
    intro η hη
    let X0 : (X → Y') → X × Y → ℝ := fun f z => ℓ (fs z.1) z.2 - ℓ (f z.1) z.2
    let g : (X → Y') → X × Y → ℝ := fun f z => (η / T) * (X0 f z - ∫ z', X0 f z' ∂M)
    have hX0int : ∀ f ∈ F, ∫ z', X0 f z' ∂M = popLoss M ℓ fs - popLoss M ℓ f := by
      intro f hf
      exact integral_sub (Integrable.of_mem_Icc a b (hmeas fs hfs).aemeasurable (hbdd fs hfs))
        (Integrable.of_mem_Icc a b (hmeas f hf).aemeasurable (hbdd f hf))
    have hgb : ∀ f ∈ F, Integrable (fun z => Real.exp (g f z)) M ∧
        ∫ z, Real.exp (g f z) ∂M ≤ Real.exp ((b - a) ^ 2 * (η / T) ^ 2 / 2) :=
      fun f hf => hoeffding_step M (X0 f) ((hmeas fs hfs).sub (hmeas f hf)) (b - a) (by
        filter_upwards [hbdd fs hfs, hbdd f hf] with z h1 h2
        constructor <;> simp only [X0] <;> linarith [h1.1, h1.2, h2.1, h2.2]) (η / T)
    have hgain := gibbs_select (dataLaw M T) F hF fhat hfhat.mem
      (fun D => η * excessLoss M ℓ F hF (fhat D)) (fun f D => ∑ i, g f (D i)) ?_
      (integrable_comp_sel _ F fhat hfhat.mem hfhat.measurableSet
        (fun f => η * excessLoss M ℓ F hF f))
      (fun f hf => (exp_sum_facts M T (g f) (hgb f hf).1).1)
      ((b - a) ^ 2 * η ^ 2 / (2 * T)) ?_
    · rw [integral_const_mul] at hgain
      have e : Real.log F.card / η + η * ((b - a) ^ 2 / (2 * T)) =
          (Real.log F.card + (b - a) ^ 2 * η ^ 2 / (2 * T)) / η := by
        field_simp
      rw [e, le_div_iff₀ hη]; linarith
    · intro D
      have hm := hfhat.isMin D fs hfs
      simp only [empLoss] at hm
      have hm' := le_of_mul_le_mul_left hm (by positivity : (0:ℝ) < 1 / T)
      have hsum : ∑ i, g (fhat D) (D i) = (η / T) * (∑ i, ℓ (fs (D i).1) (D i).2 -
          ∑ i, ℓ (fhat D (D i).1) (D i).2) -
          η * (popLoss M ℓ fs - popLoss M ℓ (fhat D)) := by
        simp only [g, X0]
        rw [hX0int _ (hfhat.mem D), ← Finset.mul_sum, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      rw [hsum]
      unfold excessLoss
      rw [hfsmin]
      have : 0 ≤ (η / T) * (∑ i, ℓ (fs (D i).1) (D i).2 - ∑ i, ℓ (fhat D (D i).1) (D i).2) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
    · intro f hf
      show ∫ D, Real.exp (∑ i, g f (D i)) ∂(Measure.pi fun _ : Fin T => M) ≤ _
      rw [(exp_sum_facts M T (g f) (hgb f hf).1).2]
      calc (∫ z, Real.exp (g f z) ∂M) ^ T ≤ Real.exp ((b - a) ^ 2 * (η / T) ^ 2 / 2) ^ T :=
            pow_le_pow_left₀ (integral_nonneg fun z => (Real.exp_pos _).le) (hgb f hf).2 T
        _ = Real.exp ((b - a) ^ 2 * η ^ 2 / (2 * T)) := by
            rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hopt := opt_lemma _ _ _ hlog (by positivity) hkey
  have hle : Real.log F.card * ((b - a) ^ 2 / (2 * T)) ≤
      ((b - a) * Real.sqrt (Real.log F.card / T)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : Real.log F.card * ((b - a) ^ 2 / (2 * T)) = (b - a) ^ 2 * (Real.log F.card / T) / 2 := by
      field_simp
    rw [this]
    have : 0 ≤ (b - a) ^ 2 * (Real.log F.card / T) := by positivity
    linarith
  have hs := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_sq (mul_nonneg (sub_nonneg.2 hab) (Real.sqrt_nonneg _))] at hs
  have : 0 ≤ (b - a) * Real.sqrt (Real.log F.card / T) :=
    mul_nonneg (sub_nonneg.2 hab) (Real.sqrt_nonneg _)
  rw [mul_assoc]
  linarith

lemma part2 {X : Type u} [MeasurableSpace X]
    (M : Measure (X × ℝ)) [IsProbabilityMeasure M]
    (F : Finset (X → ℝ)) (hF : F.Nonempty) (hmeas : ∀ f ∈ F, Measurable f)
    (hrange : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ᵐ z ∂M, z.2 ∈ Set.Icc (0 : ℝ) 1)
    (hspec : IsWellSpecified M F)
    (T : ℕ) (hT : 0 < T) (fhat : (Fin T → X × ℝ) → X → ℝ) (hfhat : IsERM sqLoss F fhat) :
    ∫ D, excessLoss M sqLoss F hF (fhat D) ∂(dataLaw M T) ≤
      16 * Real.log (F.card : ℝ) / (T : ℝ) := by
  obtain ⟨fs, hfs, hreg⟩ := hspec
  have hTpos : (0:ℝ) < T := by exact_mod_cast hT
  have mf : ∀ f ∈ F, Measurable fun z : X × ℝ => f z.1 := fun f hf => (hmeas f hf).comp measurable_fst
  -- integrability facts
  have Isq : ∀ f ∈ F, Integrable (fun z : X × ℝ => (f z.1 - z.2) ^ 2) M := by
    intro f hf
    refine Integrable.of_mem_Icc 0 1 (((mf f hf).sub measurable_snd).pow_const 2).aemeasurable ?_
    filter_upwards [hy] with z hz
    have := hrange f hf z.1
    constructor
    · positivity
    · nlinarith [this.1, this.2, hz.1, hz.2]
  have Idd : ∀ f ∈ F, Integrable (fun z : X × ℝ => (f z.1 - fs z.1) ^ 2) M := by
    intro f hf
    refine Integrable.of_mem_Icc 0 1 (((mf f hf).sub (mf fs hfs)).pow_const 2).aemeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have h1 := hrange f hf z.1
    have h2 := hrange fs hfs z.1
    constructor
    · positivity
    · nlinarith [h1.1, h1.2, h2.1, h2.2]
  have Idy : ∀ f ∈ F, Integrable (fun z : X × ℝ => (f z.1 - fs z.1) * z.2) M := by
    intro f hf
    refine Integrable.of_mem_Icc (-1) 1
      (((mf f hf).sub (mf fs hfs)).mul measurable_snd).aemeasurable ?_
    filter_upwards [hy] with z hz
    have h1 := hrange f hf z.1
    have h2 := hrange fs hfs z.1
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, hz.1, hz.2]
  have Idf : ∀ f ∈ F, Integrable (fun z : X × ℝ => (f z.1 - fs z.1) * fs z.1) M := by
    intro f hf
    refine Integrable.of_mem_Icc (-1) 1
      (((mf f hf).sub (mf fs hfs)).mul (mf fs hfs)).aemeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have h1 := hrange f hf z.1
    have h2 := hrange fs hfs z.1
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  -- orthogonality from the regression function
  have horth : ∀ f ∈ F, ∫ z, (f z.1 - fs z.1) * z.2 ∂M = ∫ z, (f z.1 - fs z.1) * fs z.1 ∂M := by
    intro f hf
    have hm : MeasurableSpace.comap Prod.fst ‹MeasurableSpace X› ≤
        (inferInstance : MeasurableSpace (X × ℝ)) := measurable_fst.comap_le
    have hhm : StronglyMeasurable[MeasurableSpace.comap Prod.fst ‹MeasurableSpace X›]
        (fun z : X × ℝ => f z.1 - fs z.1) :=
      (((hmeas f hf).sub (hmeas fs hfs)).comp (comap_measurable Prod.fst)).stronglyMeasurable
    have h1 := condExp_mul_of_stronglyMeasurable_left hhm (Idy f hf) hreg.1
    calc ∫ z, (f z.1 - fs z.1) * z.2 ∂M
        = ∫ z, (M[(fun z : X × ℝ => f z.1 - fs z.1) * (fun z : X × ℝ => z.2) |
            MeasurableSpace.comap Prod.fst ‹MeasurableSpace X›]) z ∂M :=
          (integral_condExp hm).symm
      _ = _ := integral_congr_ae (by
          filter_upwards [h1, hreg.2] with z hz1 hz2
          rw [hz1, Pi.mul_apply, ← hz2])
  -- Lemma 1: excess = L² distance
  have hΔ : ∀ f ∈ F, popLoss M sqLoss f - popLoss M sqLoss fs =
      ∫ z, (f z.1 - fs z.1) ^ 2 ∂M := by
    intro f hf
    unfold popLoss sqLoss
    rw [← integral_sub (Isq f hf) (Isq fs hfs)]
    have e : ∀ z : X × ℝ, (f z.1 - z.2) ^ 2 - (fs z.1 - z.2) ^ 2 =
        (f z.1 - fs z.1) ^ 2 + 2 * ((f z.1 - fs z.1) * fs z.1 - (f z.1 - fs z.1) * z.2) := by
      intro z; ring
    simp_rw [e]
    have I2 : Integrable (fun z : X × ℝ => 2 * ((f z.1 - fs z.1) * fs z.1 - (f z.1 - fs z.1) * z.2)) M :=
      ((Idf f hf).sub (Idy f hf)).const_mul 2
    have I3 : Integrable (fun z : X × ℝ => (f z.1 - fs z.1) * fs z.1 - (f z.1 - fs z.1) * z.2) M :=
      (Idf f hf).sub (Idy f hf)
    rw [integral_add (Idd f hf) I2, integral_const_mul,
      integral_sub (Idf f hf) (Idy f hf), horth f hf]
    ring
  have hinf : F.inf' hF (popLoss M sqLoss) = popLoss M sqLoss fs := by
    refine le_antisymm (Finset.inf'_le _ hfs) (Finset.le_inf' _ _ fun f hf => ?_)
    have h1 := hΔ f hf
    have h2 : 0 ≤ ∫ z, (f z.1 - fs z.1) ^ 2 ∂M := integral_nonneg fun z => sq_nonneg _
    linarith
  -- one-sample exponential moment
  let Zf : (X → ℝ) → X × ℝ → ℝ := fun f z => sqLoss (f z.1) z.2 - sqLoss (fs z.1) z.2
  let Δ : (X → ℝ) → ℝ := fun f => popLoss M sqLoss f - popLoss M sqLoss fs
  let g : (X → ℝ) → X × ℝ → ℝ := fun f z => -Zf f z / 8 + Δ f / 16
  have hmgf : ∀ f ∈ F, Integrable (fun z => Real.exp (-Zf f z / 8)) M ∧
      ∫ z, Real.exp (-Zf f z / 8) ∂M ≤ Real.exp (-Δ f / 16) := by
    intro f hf
    have hZm : Measurable (Zf f) := by
      simp only [Zf, sqLoss]
      exact (((mf f hf).sub measurable_snd).pow_const 2).sub
        (((mf fs hfs).sub measurable_snd).pow_const 2)
    have hZb : ∀ᵐ z ∂M, |Zf f z| ≤ 1 ∧ (Zf f z) ^ 2 ≤ 4 * (f z.1 - fs z.1) ^ 2 := by
      filter_upwards [hy] with z hz
      have h1 := hrange f hf z.1
      have h2 := hrange fs hfs z.1
      have e : Zf f z = (f z.1 - fs z.1) * (f z.1 + fs z.1 - 2 * z.2) := by
        simp only [Zf, sqLoss]; ring
      have hq : (f z.1 + fs z.1 - 2 * z.2) ^ 2 ≤ 4 := by
        nlinarith [h1.1, h1.2, h2.1, h2.2, hz.1, hz.2]
      refine ⟨?_, ?_⟩
      · rw [abs_le]; simp only [Zf, sqLoss]
        constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, hz.1, hz.2]
      · rw [e, mul_pow]; nlinarith [sq_nonneg (f z.1 - fs z.1)]
    have hI : Integrable (fun z => Real.exp (-Zf f z / 8)) M := by
      refine Integrable.of_mem_Icc 0 (Real.exp 1)
        (Real.measurable_exp.comp (hZm.neg.div_const 8)).aemeasurable ?_
      filter_upwards [hZb] with z hz
      refine ⟨(Real.exp_pos _).le, Real.exp_le_exp.2 ?_⟩
      have := (abs_le.1 hz.1).1
      linarith
    refine ⟨hI, ?_⟩
    have hZint : Integrable (Zf f) M := (Isq f hf).sub (Isq fs hfs)
    have hpt : ∀ᵐ z ∂M, Real.exp (-Zf f z / 8) ≤ 1 + (-Zf f z / 8) + (f z.1 - fs z.1) ^ 2 / 16 := by
      filter_upwards [hZb] with z hz
      have hx : |(-Zf f z / 8)| ≤ 1 := by
        rw [abs_div, abs_neg]; norm_num
        linarith [hz.1]
      have h := Real.abs_exp_sub_one_sub_id_le hx
      have h' := (abs_le.1 h).2
      have : (-Zf f z / 8) ^ 2 ≤ (f z.1 - fs z.1) ^ 2 / 16 := by
        have := hz.2; nlinarith
      linarith
    have hR : Integrable (fun z => 1 + (-Zf f z / 8) + (f z.1 - fs z.1) ^ 2 / 16) M :=
      ((integrable_const 1).add (hZint.neg.div_const 8)).add ((Idd f hf).div_const 16)
    have hEZ : ∫ z, Zf f z ∂M = Δ f := by
      simp only [Zf, Δ]; unfold popLoss
      exact integral_sub (by simpa [sqLoss] using Isq f hf) (by simpa [sqLoss] using Isq fs hfs)
    calc ∫ z, Real.exp (-Zf f z / 8) ∂M
        ≤ ∫ z, (1 + (-Zf f z / 8) + (f z.1 - fs z.1) ^ 2 / 16) ∂M := integral_mono_ae hI hR hpt
      _ = 1 - Δ f / 8 + Δ f / 16 := by
          have J1 : Integrable (fun z => 1 + (-Zf f z / 8)) M :=
            (integrable_const 1).add (hZint.neg.div_const 8)
          have J2 : Integrable (fun z => (-Zf f z / 8)) M := hZint.neg.div_const 8
          have J3 : Integrable (fun z => (f z.1 - fs z.1) ^ 2 / 16) M := (Idd f hf).div_const 16
          rw [integral_add J1 J3, integral_add (integrable_const 1) J2, integral_div, integral_div,
            integral_neg, hEZ, ← hΔ f hf]
          simp only [Δ]; simp; ring
      _ = (-Δ f / 16) + 1 := by ring
      _ ≤ Real.exp (-Δ f / 16) := Real.add_one_le_exp _
  have hgI : ∀ f ∈ F, Integrable (fun z => Real.exp (g f z)) M := by
    intro f hf
    simp only [g, Real.exp_add]
    exact (hmgf f hf).1.mul_const _
  have : IsProbabilityMeasure (dataLaw M T) := by unfold dataLaw; infer_instance
  have hgain := gibbs_select (dataLaw M T) F hF fhat hfhat.mem
    (fun D => ((T : ℝ) / 16) * excessLoss M sqLoss F hF (fhat D)) (fun f D => ∑ i, g f (D i)) ?_
    (integrable_comp_sel _ F fhat hfhat.mem hfhat.measurableSet
      (fun f => ((T : ℝ) / 16) * excessLoss M sqLoss F hF f))
    (fun f hf => (exp_sum_facts M T (g f) (hgI f hf)).1) 0 ?_
  · rw [integral_const_mul, add_zero] at hgain
    rw [le_div_iff₀ hTpos]
    linarith
  · intro D
    have hm := hfhat.isMin D fs hfs
    simp only [empLoss] at hm
    have hm' := le_of_mul_le_mul_left hm (by positivity : (0:ℝ) < 1 / T)
    have hsum : ∑ i, g (fhat D) (D i) = -(1 / 8) * (∑ i, sqLoss (fhat D (D i).1) (D i).2 -
        ∑ i, sqLoss (fs (D i).1) (D i).2) + T * Δ (fhat D) / 16 := by
      simp only [g, Zf, neg_div, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
        Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    unfold excessLoss
    rw [hinf]
    simp only [Δ]
    have : 0 ≤ -(1 / 8) * (∑ i, sqLoss (fhat D (D i).1) (D i).2 -
        ∑ i, sqLoss (fs (D i).1) (D i).2) := by nlinarith
    nlinarith
  · intro f hf
    show ∫ D, Real.exp (∑ i, g f (D i)) ∂(Measure.pi fun _ : Fin T => M) ≤ _
    rw [(exp_sum_facts M T (g f) (hgI f hf)).2, Real.exp_zero]
    have h1 : ∫ z, Real.exp (g f z) ∂M ≤ 1 := by
      simp only [g, Real.exp_add]
      rw [integral_mul_const]
      calc (∫ z, Real.exp (-Zf f z / 8) ∂M) * Real.exp (Δ f / 16)
          ≤ Real.exp (-Δ f / 16) * Real.exp (Δ f / 16) :=
            mul_le_mul_of_nonneg_right (hmgf f hf).2 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    exact pow_le_one₀ (integral_nonneg fun z => (Real.exp_pos _).le) h1

end FoundationsRL.StatLearning.Prop1Aux

open FoundationsRL.StatLearning FoundationsRL.StatLearning.Prop1Aux in
theorem solution : ∃ C : ℝ, 0 < C ∧
    (∀ (X : Type u) (Y : Type v) (Y' : Type w) [MeasurableSpace X] [MeasurableSpace Y]
      (M : Measure (X × Y)) [IsProbabilityMeasure M] (ℓ : Y' → Y → ℝ)
      (F : Finset (X → Y')) (hF : F.Nonempty)
      (_hmeas : ∀ f ∈ F, Measurable fun z : X × Y => ℓ (f z.1) z.2)
      (a b : ℝ) (_hbdd : ∀ f ∈ F, ∀ᵐ z ∂M, ℓ (f z.1) z.2 ∈ Set.Icc a b)
      (T : ℕ) (_hT : 0 < T) (fhat : (Fin T → X × Y) → X → Y') (_hfhat : IsERM ℓ F fhat),
      ∫ D, excessLoss M ℓ F hF (fhat D) ∂(dataLaw M T) ≤
        C * (b - a) * Real.sqrt (Real.log (F.card : ℝ) / (T : ℝ))) ∧
    (∀ (X : Type u) [MeasurableSpace X]
      (M : Measure (X × ℝ)) [IsProbabilityMeasure M]
      (F : Finset (X → ℝ)) (hF : F.Nonempty) (hmeas : ∀ f ∈ F, Measurable f)
      (hrange : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
      (hy : ∀ᵐ z ∂M, z.2 ∈ Set.Icc (0 : ℝ) 1)
      (_hspec : IsWellSpecified M F)
      (T : ℕ) (_hT : 0 < T) (fhat : (Fin T → X × ℝ) → X → ℝ) (_hfhat : IsERM sqLoss F fhat),
      ∫ D, excessLoss M sqLoss F hF (fhat D) ∂(dataLaw M T) ≤
        C * Real.log (F.card : ℝ) / (T : ℝ)) :=
  ⟨16, by norm_num,
    fun X Y Y' _ _ M _ ℓ F hF hmeas a b hbdd T hT fhat hfhat =>
      part1 M ℓ F hF hmeas a b hbdd T hT fhat hfhat,
    fun X _ M _ F hF hmeas hrange hy hspec T hT fhat hfhat =>
      part2 M F hF hmeas hrange hy hspec T hT fhat hfhat⟩
