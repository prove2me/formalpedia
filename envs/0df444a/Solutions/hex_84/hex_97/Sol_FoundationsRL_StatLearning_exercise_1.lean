-- Prove2me | solution 1 for FoundationsRL.StatLearning.exercise_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:35:17.11765+00:00
-- url     : https://prove2.me/submissions/cf6874b7-5289-46d3-9b11-b41ccd8cad98

import Mathlib
import Definitions.hex_63.hex_c8.Def_FoundationsRL_StatLearning_excessLoss
import Definitions.hex_e1.hex_a1.Def_FoundationsRL_StatLearning_sqLoss
import Definitions.hex_20.hex_e5.Def_FoundationsRL_StatLearning_dataLaw
import Definitions.hex_69.hex_82.Def_FoundationsRL_StatLearning_IsERM
import Definitions.hex_3c.hex_40.Def_FoundationsRL_StatLearning_IsWellSpecified
open MeasureTheory ProbabilityTheory
universe u v w


namespace FoundationsRL.StatLearning.Ex1Aux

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

lemma gibbs_tail {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Finset ι) (hF : F.Nonempty) (sel : Ω → ι) (hsel : ∀ ω, sel ω ∈ F)
    (U : Ω → ℝ) (V : ι → Ω → ℝ) (hUV : ∀ ω, U ω ≤ V (sel ω) ω)
    (hV : ∀ i ∈ F, Integrable (fun ω => Real.exp (V i ω)) μ)
    (B : ℝ) (hB : ∀ i ∈ F, ∫ ω, Real.exp (V i ω) ∂μ ≤ Real.exp B) (δ : ℝ) (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | U ω ≤ Real.log ((F.card : ℝ) / δ) + B} := by
  have hcard : (0:ℝ) < F.card := by exact_mod_cast hF.card_pos
  set S : Ω → ℝ := fun ω => ∑ i ∈ F, Real.exp (V i ω) with hSdef
  set ε := (F.card : ℝ) * Real.exp B / δ with hεdef
  have hεpos : 0 < ε := by positivity
  have hS : Integrable S μ := integrable_finsetSum F hV
  have hint : ∫ ω, S ω ∂μ ≤ F.card * Real.exp B := by
    simp only [hSdef]; rw [integral_finsetSum F hV]
    calc ∑ i ∈ F, ∫ ω, Real.exp (V i ω) ∂μ ≤ ∑ i ∈ F, Real.exp B := Finset.sum_le_sum hB
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω =>
      (Finset.sum_nonneg fun i _ => (Real.exp_pos (V i ω)).le : (0:ℝ) ≤ S ω)) hS ε
  have hbad : μ.real {ω | ε ≤ S ω} ≤ δ := by
    have : ε * μ.real {ω | ε ≤ S ω} ≤ ε * δ := by
      calc _ ≤ _ := hmk
        _ ≤ F.card * Real.exp B := hint
        _ = ε * δ := by rw [hεdef]; field_simp
    exact le_of_mul_le_mul_left this hεpos
  have hsub : {ω | U ω ≤ Real.log ((F.card : ℝ) / δ) + B}ᶜ ⊆ {ω | ε ≤ S ω} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le] at hω ⊢
    have h1 : Real.exp (Real.log ((F.card : ℝ) / δ) + B) ≤ Real.exp (V (sel ω) ω) :=
      Real.exp_le_exp.2 (by linarith [hUV ω])
    rw [Real.exp_add, Real.exp_log (by positivity)] at h1
    have h2 : Real.exp (V (sel ω) ω) ≤ S ω :=
      Finset.single_le_sum (f := fun i => Real.exp (V i ω)) (fun i _ => (Real.exp_pos _).le)
        (hsel ω)
    have : ε = (F.card : ℝ) / δ * Real.exp B := by rw [hεdef]; ring
    rw [this]; linarith
  have hun := measureReal_union_le (μ := μ) {ω | U ω ≤ Real.log ((F.card : ℝ) / δ) + B}
    {ω | U ω ≤ Real.log ((F.card : ℝ) / δ) + B}ᶜ
  rw [Set.union_compl_self] at hun
  simp only [probReal_univ] at hun
  have := measureReal_mono (μ := μ) hsub
  linarith

lemma ex1_core {X : Type u} [MeasurableSpace X]
    (M : Measure (X × ℝ)) [IsProbabilityMeasure M]
    (F : Finset (X → ℝ)) (hF : F.Nonempty) (hmeas : ∀ f ∈ F, Measurable f)
    (hrange : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ᵐ z ∂M, z.2 ∈ Set.Icc (0 : ℝ) 1)
    (hspec : IsWellSpecified M F)
    (T : ℕ) (hT : 0 < T) (fhat : (Fin T → X × ℝ) → X → ℝ) (hfhat : IsERM sqLoss F fhat)
    (δ : ℝ) (hδ0 : 0 < δ) :
    1 - δ ≤ (dataLaw M T).real {D | excessLoss M sqLoss F hF (fhat D) ≤
      16 * Real.log ((F.card : ℝ) / δ) / (T : ℝ)} := by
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
  have hgain := gibbs_tail (dataLaw M T) F hF fhat hfhat.mem
    (fun D => ((T : ℝ) / 16) * excessLoss M sqLoss F hF (fhat D)) (fun f D => ∑ i, g f (D i)) ?_
    (fun f hf => (exp_sum_facts M T (g f) (hgI f hf)).1) 0 ?_ δ hδ0
  · refine hgain.trans (measureReal_mono (fun D hD => ?_))
    simp only [Set.mem_setOf_eq, add_zero] at hD ⊢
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

end FoundationsRL.StatLearning.Ex1Aux

open FoundationsRL.StatLearning FoundationsRL.StatLearning.Ex1Aux in
theorem solution : ∃ C : ℝ, 0 < C ∧
    ∀ (X : Type u) [MeasurableSpace X]
    (M : Measure (X × ℝ)) [IsProbabilityMeasure M]
    (F : Finset (X → ℝ)) (hF : F.Nonempty) (hmeas : ∀ f ∈ F, Measurable f)
    (hrange : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hy : ∀ᵐ z ∂M, z.2 ∈ Set.Icc (0 : ℝ) 1)
    (_hspec : IsWellSpecified M F)
    (T : ℕ) (_hT : 0 < T) (fhat : (Fin T → X × ℝ) → X → ℝ) (_hfhat : IsERM sqLoss F fhat)
    (δ : ℝ) (_hδ0 : 0 < δ) (_hδ1 : δ < 1),
    1 - δ ≤ (dataLaw M T).real {D | excessLoss M sqLoss F hF (fhat D) ≤
      C * Real.log ((F.card : ℝ) / δ) / (T : ℝ)} :=
  ⟨16, by norm_num, fun X _ M _ F hF hmeas hrange hy hspec T hT fhat hfhat δ hδ0 _ =>
    ex1_core M F hF hmeas hrange hy hspec T hT fhat hfhat δ hδ0⟩
