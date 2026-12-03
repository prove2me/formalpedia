-- Prove2me | solution 1 for DataDepProb.Discrete.fact_4_4
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:35:26.024589+00:00
-- url     : https://prove2.me/submissions/82b64986-2a74-4b07-ba1f-29b8e2a02724

import Mathlib
import Definitions.hex_1c.hex_67.Def_DataDepProb_Discrete_Divergence

open MeasureTheory ProbabilityTheory DataDepProb.Discrete

lemma fact44_core {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hχ : chiSq μ ν < ⊤) (f : α → ℝ) (hf : MemLp f 2 ν) :
    Integrable f μ ∧
      |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ Real.sqrt ((chiSq μ ν).toReal * ∫ x, f x ^ 2 ∂ν) := by
  have hac : μ ≪ ν := by
    by_contra h
    simp [chiSq, h] at hχ
  set r : α → ℝ := fun x => (μ.rnDeriv ν x).toReal with hr_def
  have hr : Measurable r := (Measure.measurable_rnDeriv μ ν).ennreal_toReal
  have hχeq : chiSq μ ν = ∫⁻ x, ENNReal.ofReal ((r x - 1) ^ 2) ∂ν := by simp [chiSq, hac, r]
  have hint : Integrable (fun x => (r x - 1) ^ 2) ν := by
    refine ⟨(by fun_prop : Measurable fun x => (r x - 1) ^ 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _), ← hχeq]
    exact hχ
  have hχreal : (chiSq μ ν).toReal = ∫ x, (r x - 1) ^ 2 ∂ν := by
    rw [hχeq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _) hint.1]
  have hmem : MemLp (fun x => r x - 1) 2 ν :=
    (memLp_two_iff_integrable_sq (by fun_prop : Measurable fun x => r x - 1).aestronglyMeasurable).2
      hint
  have hprod : Integrable (fun x => f x * (r x - 1)) ν := hf.integrable_mul hmem
  have hfi : Integrable f ν := hf.integrable one_le_two
  have key : Integrable (fun x => r x • f x) ν := by
    refine (hprod.add hfi).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply, smul_eq_mul]
    ring
  have hfμ : Integrable f μ := (integrable_rnDeriv_smul_iff hac).1 key
  refine ⟨hfμ, ?_⟩
  have heq : ∫ x, f x ∂μ - ∫ x, f x ∂ν = ∫ x, f x * (r x - 1) ∂ν := by
    rw [← integral_rnDeriv_smul hac, ← integral_sub key hfi]
    congr 1 with x
    simp only [smul_eq_mul, r]
    ring
  rw [heq]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := ν) (p := 2) (q := 2)
    Real.HolderConjugate.two_two (f := fun x => |f x|) (g := fun x => |r x - 1|)
    (ae_of_all _ fun x => abs_nonneg _) (ae_of_all _ fun x => abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using hf.norm) (by simpa [Real.norm_eq_abs] using hmem.norm)
  simp only [Real.rpow_two, sq_abs] at hCS
  calc |∫ x, f x * (r x - 1) ∂ν| ≤ ∫ x, |f x * (r x - 1)| ∂ν := abs_integral_le_integral_abs
    _ = ∫ x, |f x| * |r x - 1| ∂ν := by simp_rw [abs_mul]
    _ ≤ _ := hCS
    _ = Real.sqrt ((chiSq μ ν).toReal * ∫ x, f x ^ 2 ∂ν) := by
      rw [hχreal, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, mul_comm,
        Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _)]

lemma fact44_B {α : Type*} [MeasurableSpace α] (ρ : Measure α) [IsFiniteMeasure ρ] (c : ℝ)
    (hc : 0 ≤ c) (f : α → ℝ) (hf : MemLp f 2 ρ) (B : ℝ) (hB : ∀ x, 0 ≤ f x ∧ f x ≤ B) :
    Real.sqrt (c * ∫ x, f x ^ 2 ∂ρ) ≤ Real.sqrt (c * B * ∫ x, f x ∂ρ) := by
  apply Real.sqrt_le_sqrt
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  rw [← integral_const_mul]
  refine integral_mono hf.integrable_sq ((hf.integrable one_le_two).const_mul B) fun x => ?_
  have := hB x
  simp only
  nlinarith

lemma fact44_ac {α : Type*} [MeasurableSpace α] (μ ν : Measure α) (hχ : chiSq μ ν < ⊤) :
    μ ≪ ν := by
  by_contra h
  simp [chiSq, h] at hχ

lemma fact44_bind {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (ρ : Measure α)
    [IsProbabilityMeasure ρ] (K : Kernel α β) [IsMarkovKernel K] :
    ρ.bind K = (ρ ⊗ₘ K).map Prod.snd := by
  rw [← Measure.snd, Measure.snd_compProd]

lemma fact44_jensen {β : Type*} [MeasurableSpace β] (P : Measure β) [IsProbabilityMeasure P]
    (g : β → ℝ) (hg : MemLp g 2 P) : (∫ y, g y ∂P) ^ 2 ≤ ∫ y, g y ^ 2 ∂P := by
  have := variance_nonneg g P
  rw [variance_eq_sub hg] at this
  simp only [Pi.pow_apply] at this
  linarith

lemma fact44_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hχ : chiSq μ ν < ⊤)
    (K : Kernel α β) [IsMarkovKernel K] (g : β → ℝ) (hgm : StronglyMeasurable g)
    (hg : MemLp g 2 (ν.bind K)) :
    |∫ y, g y ∂(μ.bind K) - ∫ y, g y ∂(ν.bind K)| ≤
      Real.sqrt ((chiSq μ ν).toReal * ∫ y, g y ^ 2 ∂(ν.bind K)) := by
  have hac := fact44_ac μ ν hχ
  have hmap : ∀ (ρ : Measure α) [IsProbabilityMeasure ρ] (φ : β → ℝ), StronglyMeasurable φ →
      (Integrable φ (ρ.bind K) ↔ Integrable (fun p => φ p.2) (ρ ⊗ₘ K)) ∧
      ∫ y, φ y ∂(ρ.bind K) = ∫ p, φ p.2 ∂(ρ ⊗ₘ K) := by
    intro ρ _ φ hφ
    rw [fact44_bind]
    exact ⟨integrable_map_measure hφ.aestronglyMeasurable measurable_snd.aemeasurable,
      integral_map measurable_snd.aemeasurable hφ.aestronglyMeasurable⟩
  have hgsq : StronglyMeasurable fun y => g y ^ 2 := hgm.pow 2
  have h2 : Integrable (fun p : α × β => g p.2 ^ 2) (ν ⊗ₘ K) :=
    ((hmap ν _ hgsq).1).1 hg.integrable_sq
  obtain ⟨hae, hS⟩ := (Measure.integrable_compProd_iff h2.aestronglyMeasurable).1 h2
  have hS' : Integrable (fun x => ∫ y, g y ^ 2 ∂(K x)) ν := by
    refine hS.congr (ae_of_all _ fun x => ?_)
    simp only [norm_pow, Real.norm_eq_abs, sq_abs]
  have hmemK : ∀ᵐ x ∂ν, MemLp g 2 (K x) := hae.mono fun x hx =>
    (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).2 hx
  have hL2 : ∀ φ : β → ℝ, StronglyMeasurable φ → (∀ y, φ y ^ 2 = g y ^ 2) →
      MemLp (fun x => ∫ y, φ y ∂(K x)) 2 ν := by
    intro φ hφ hφg
    have hm := hφ.integral_kernel (κ := K)
    refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2
      (hS'.mono' (hm.aestronglyMeasurable.pow 2) ?_)
    filter_upwards [hae] with x hx
    have hφm : MemLp φ 2 (K x) := (memLp_two_iff_integrable_sq hφ.aestronglyMeasurable).2
      (by simpa only [hφg] using hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa only [hφg] using fact44_jensen (K x) φ hφm
  have hH := hL2 g hgm fun _ => rfl
  have hA := hL2 (fun y => ‖g y‖) hgm.norm fun y => by simp [Real.norm_eq_abs, sq_abs]
  obtain ⟨-, hcore⟩ := fact44_core μ ν hχ _ hH
  obtain ⟨hAμ, -⟩ := fact44_core μ ν hχ _ hA
  have hμint : Integrable (fun p : α × β => g p.2) (μ ⊗ₘ K) :=
    (Measure.integrable_compProd_iff (hgm.comp_measurable measurable_snd).aestronglyMeasurable).2
      ⟨hac.ae_le (hmemK.mono fun x hx => hx.integrable one_le_two), hAμ⟩
  have hνint : Integrable (fun p : α × β => g p.2) (ν ⊗ₘ K) :=
    ((hmap ν g hgm).1).1 (hg.integrable one_le_two)
  rw [(hmap μ g hgm).2, (hmap ν g hgm).2, Measure.integral_compProd hμint,
    Measure.integral_compProd hνint]
  refine hcore.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg))
  rw [(hmap ν _ hgsq).2, Measure.integral_compProd h2]
  refine integral_mono_ae hH.integrable_sq hS' ?_
  filter_upwards [hmemK] with x hx
  exact fact44_jensen (K x) g hx

theorem solution {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hχ : DataDepProb.Discrete.chiSq μ ν < ⊤) :
    (∀ f : α → ℝ, MemLp f 2 ν →
      |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ Real.sqrt ((chiSq μ ν).toReal * ∫ x, f x ^ 2 ∂ν) ∧
      ∀ B : ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ B) →
        Real.sqrt ((chiSq μ ν).toReal * ∫ x, f x ^ 2 ∂ν) ≤
          Real.sqrt ((chiSq μ ν).toReal * B * ∫ x, f x ∂ν)) ∧
    ∀ (β : Type*) [MeasurableSpace β] (K : Kernel α β) [IsMarkovKernel K] (g : β → ℝ),
      MemLp g 2 (ν.bind K) →
      |∫ y, g y ∂(μ.bind K) - ∫ y, g y ∂(ν.bind K)| ≤
          Real.sqrt ((chiSq μ ν).toReal * ∫ y, g y ^ 2 ∂(ν.bind K)) ∧
        ∀ B : ℝ, (∀ y, 0 ≤ g y ∧ g y ≤ B) →
          Real.sqrt ((chiSq μ ν).toReal * ∫ y, g y ^ 2 ∂(ν.bind K)) ≤
            Real.sqrt ((chiSq μ ν).toReal * B * ∫ y, g y ∂(ν.bind K)) := by
  refine ⟨fun f hf => ⟨(fact44_core μ ν hχ f hf).2,
    fact44_B ν _ ENNReal.toReal_nonneg f hf⟩, fun β _ K _ g hg => ⟨?_,
    fact44_B _ _ ENNReal.toReal_nonneg g hg⟩⟩
  have hacK : μ.bind K ≪ ν.bind K := by
    rw [fact44_bind, fact44_bind]
    exact ((fact44_ac μ ν hχ).compProd_left K).map measurable_snd
  have he := hg.1.ae_eq_mk
  have hg' : MemLp (hg.1.mk g) 2 (ν.bind K) := hg.ae_eq he
  have h := fact44_kernel μ ν hχ K _ hg.1.stronglyMeasurable_mk hg'
  have h3 : ∫ y, g y ^ 2 ∂(ν.bind K) = ∫ y, hg.1.mk g y ^ 2 ∂(ν.bind K) :=
    integral_congr_ae (he.mono fun x hx => by simp only [hx])
  rwa [integral_congr_ae (hacK.ae_le he), integral_congr_ae he, h3]
