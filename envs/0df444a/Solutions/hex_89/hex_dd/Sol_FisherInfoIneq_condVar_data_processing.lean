-- Prove2me | solution 1 for FisherInfoIneq.condVar_data_processing
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T19:17:30.469482+00:00
-- url     : https://prove2.me/submissions/d8675da3-5b4d-4873-a58e-0a4992c3e9e0

import Mathlib
import Definitions.hex_9c.hex_75.Def_FisherInfoIneq_mmse
import Definitions.hex_71.hex_f5.Def_FisherInfoIneq_IsMarkovChain

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
open FisherInfoIneq

namespace FisherInfoIneqM3

lemma lintegral_sq_sub_mean_le (ν : Measure ℝ) [IsProbabilityMeasure ν] (c : ℝ) :
    ∫⁻ w, ENNReal.ofReal ((w - ∫ w', w' ∂ν) ^ 2) ∂ν ≤
    ∫⁻ w, ENNReal.ofReal ((w - c) ^ 2) ∂ν := by
  by_cases htop : ∫⁻ w, ENNReal.ofReal ((w - c) ^ 2) ∂ν = ⊤
  · rw [htop]; exact le_top
  have hfin : ∫⁻ w, ENNReal.ofReal ((w - c) ^ 2) ∂ν < ⊤ := lt_top_iff_ne_top.mpr htop
  have hsq_int : Integrable (fun w => (w - c) ^ 2) ν := by
    refine ⟨((measurable_id.sub measurable_const).pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_le_of_lt (lintegral_mono fun w => ?_) hfin
    rw [Real.enorm_eq_ofReal (sq_nonneg _)]
  have hsub_int : Integrable (fun w => w - c) ν := by
    refine ((integrable_const (1 : ℝ)).add hsq_int).mono'
      (measurable_id.sub measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    change ‖w - c‖ ≤ 1 + (w - c) ^ 2
    rw [Real.norm_eq_abs]
    have h1 : 0 ≤ (|w - c| - 1) ^ 2 := sq_nonneg _
    have h2 : |w - c| ^ 2 = (w - c) ^ 2 := sq_abs _
    nlinarith
  have hw_int : Integrable (fun w : ℝ => w) ν :=
    (hsub_int.add (integrable_const c)).congr (Filter.Eventually.of_forall fun w => by simp)
  set m : ℝ := ∫ w', w' ∂ν
  have hmc_sq_int : Integrable (fun w => (w - m) ^ 2) ν := by
    have hrew : (fun w => (w - m) ^ 2) =
        fun w => (w - c) ^ 2 + (2 * (c - m)) * (w - c) + (c - m) ^ 2 := by
      ext w; ring
    rw [hrew]
    exact (hsq_int.add (hsub_int.const_mul _)).add (integrable_const _)
  have hzero : ∫ w, (w - m) ∂ν = 0 := by
    rw [integral_sub hw_int (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have hexpand : ∫ w, (w - c) ^ 2 ∂ν = (∫ w, (w - m) ^ 2 ∂ν) + (m - c) ^ 2 := by
    have hrew : (fun w => (w - c) ^ 2) =
        fun w => ((w - m) ^ 2 + (2 * (m - c)) * (w - m)) + (m - c) ^ 2 := by
      ext w; ring
    have hlin : Integrable (fun w => 2 * (m - c) * (w - m)) ν :=
      (hw_int.sub (integrable_const m)).const_mul _
    have hsum1 : Integrable (fun w => (w - m) ^ 2 + 2 * (m - c) * (w - m)) ν :=
      hmc_sq_int.add hlin
    rw [hrew, integral_add hsum1 (integrable_const _),
      integral_add hmc_sq_int hlin,
      integral_const_mul, hzero, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  have hle : ∫ w, (w - m) ^ 2 ∂ν ≤ ∫ w, (w - c) ^ 2 ∂ν := by
    rw [hexpand]
    linarith [sq_nonneg (m - c)]
  rw [← ofReal_integral_eq_lintegral_ofReal hmc_sq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hsq_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hle

lemma measure_eq_on_prod {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    {μ₁ μ₂ : Measure (α × γ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (A : Set α) (B : Set γ), MeasurableSet A → MeasurableSet B →
      μ₁ (A ×ˢ B) = μ₂ (A ×ˢ B)) : μ₁ = μ₂ := by
  refine ext_of_generate_finite (Set.image2 (· ×ˢ ·) {s | MeasurableSet s} {t | MeasurableSet t})
    generateFrom_prod.symm isPiSystem_prod (fun s hs => ?_) (by simp)
  rcases hs with ⟨A, hA, B, hB, rfl⟩
  exact h A B hA hB

end FisherInfoIneqM3

open FisherInfoIneqM3

theorem solution {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Ω → ℝ) (X : Ω → β) (Y : Ω → γ)
    (hW : Measurable W) (hX : Measurable X) (hY : Measurable Y)
    (hM : IsMarkovChain P W X Y) :
    mmse P W X ≤ mmse P W Y := by
  set κ : Kernel β ℝ := condDistrib W X P
  set K : Kernel Ω (ℝ × γ) := (κ.comap X hX) ×ₖ (Kernel.deterministic Y hY)
  have hjoint : P.map (fun ω => (W ω, Y ω)) = K ∘ₘ P := by
    have : IsProbabilityMeasure (P.map (fun ω => (W ω, Y ω))) :=
      Measure.isProbabilityMeasure_map (hW.prodMk hY).aemeasurable
    refine measure_eq_on_prod fun A B hA hB => ?_
    have hLHS_fin : (P.map (fun ω => (W ω, Y ω))) (A ×ˢ B) ≠ ⊤ := measure_ne_top _ _
    have hRHS_fin : (K ∘ₘ P) (A ×ˢ B) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hLHS_fin, ← ENNReal.ofReal_toReal hRHS_fin]
    congr 1
    have hLHS_val : ((P.map (fun ω => (W ω, Y ω))) (A ×ˢ B)).toReal =
        ∫ ω, (W ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω *
          (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂P := by
      rw [Measure.map_apply (hW.prodMk hY) (hA.prod hB)]
      have hind : (fun ω => (W ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω *
          (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω) =
          (W ⁻¹' A ∩ Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
        ext ω
        by_cases h1 : W ω ∈ A <;> by_cases h2 : Y ω ∈ B <;> simp [h1, h2]
      rw [hind, integral_indicator_const (1 : ℝ) ((hW hA).inter (hY hB)), smul_eq_mul, mul_one,
        measureReal_def]
      rfl
    have hRHS_val : ((K ∘ₘ P) (A ×ˢ B)).toReal =
        ∫ ω, (κ (X ω)).real A * (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂P := by
      rw [Measure.bind_apply (hA.prod hB) K.aemeasurable]
      have hK_prod : ∀ ω, K ω (A ×ˢ B) =
          κ (X ω) A * (Y ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
        intro ω
        simp only [K, Kernel.prod_apply_prod, Kernel.comap_apply, Kernel.deterministic_apply,
          Measure.dirac_apply' _ hB]
        by_cases hBω : Y ω ∈ B <;> simp [hBω]
      simp_rw [hK_prod]
      have hmeas_int : Measurable (fun ω => κ (X ω) A *
          (Y ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) ω) :=
        ((Kernel.measurable_coe κ hA).comp hX).mul (measurable_one.indicator (hY hB))
      have hne_top : ∀ᵐ ω ∂P, κ (X ω) A *
          (Y ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) ω < ⊤ :=
        Filter.Eventually.of_forall fun ω => lt_top_iff_ne_top.mpr (by
          by_cases hBω : Y ω ∈ B <;> simp [hBω, measure_ne_top])
      rw [← integral_toReal hmeas_int.aemeasurable hne_top]
      congr 1; ext ω
      rw [ENNReal.toReal_mul, measureReal_def]
      by_cases hBω : Y ω ∈ B <;> simp [hBω]
    rw [hLHS_val, hRHS_val]
    have h1A_int : Integrable ((W ⁻¹' A).indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (hW hA)
    have h1B_int : Integrable ((Y ⁻¹' B).indicator (fun _ => (1 : ℝ))) P :=
      (integrable_const (1 : ℝ)).indicator (hY hB)
    have hcondA : (fun ω => (κ (X ω)).real A) =ᵐ[P]
        P[(W ⁻¹' A).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap X inferInstance] :=
      condDistrib_ae_eq_condExp hX hW hA
    have hsm_κA : StronglyMeasurable[MeasurableSpace.comap X inferInstance]
        (fun ω => (κ (X ω)).real A) :=
      ((measurable_condDistrib hA).ennreal_toReal).stronglyMeasurable
    have hκA_bdd : ∀ ω, ‖(κ (X ω)).real A‖ ≤ 1 := fun ω => by
      rw [Real.norm_of_nonneg measureReal_nonneg, measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have hκA_1B_int : Integrable (fun ω => (κ (X ω)).real A *
        (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω) P :=
      h1B_int.mono ((hsm_κA.mono hX.comap_le).aestronglyMeasurable.mul h1B_int.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω => by
          rw [norm_mul]
          exact mul_le_of_le_one_left (norm_nonneg ((Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω))
            (hκA_bdd ω))
    have hcond_mul : P[fun ω => (κ (X ω)).real A * (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω |
        MeasurableSpace.comap X inferInstance] =ᵐ[P]
        (fun ω => (κ (X ω)).real A) *
          P[(Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap X inferInstance] :=
      condExp_mul_of_stronglyMeasurable_left hsm_κA hκA_1B_int h1B_int
    calc ∫ ω, (W ⁻¹' A).indicator (fun _ => (1 : ℝ)) ω *
          (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂P
      _ = ∫ ω, P[(W ⁻¹' A).indicator (fun _ => (1 : ℝ)) *
          (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap X inferInstance] ω ∂P :=
          (integral_condExp hX.comap_le).symm
      _ = ∫ ω, (P[(W ⁻¹' A).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap X inferInstance] *
          P[(Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap X inferInstance]) ω ∂P :=
          integral_congr_ae (hM A B hA hB)
      _ = ∫ ω, ((fun ω => (κ (X ω)).real A) *
          P[(Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap X inferInstance]) ω ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hcondA] with ω hω
          simp [hω]
      _ = ∫ ω, P[fun ω => (κ (X ω)).real A *
          (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω | MeasurableSpace.comap X inferInstance] ω ∂P :=
          integral_congr_ae hcond_mul.symm
      _ = ∫ ω, (κ (X ω)).real A * (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂P :=
          integral_condExp hX.comap_le
  set f : β → ℝ := fun x => ∫ w, w ∂(κ x)
  set g : γ → ℝ := fun y => ∫ w, w ∂(condDistrib W Y P y)
  have hf_meas : Measurable f :=
    (stronglyMeasurable_id.comp_measurable measurable_snd).integral_condDistrib.measurable
  have hg_meas : Measurable g :=
    (stronglyMeasurable_id.comp_measurable measurable_snd).integral_condDistrib.measurable
  have hY_eq : mmse P W Y =
      ∫⁻ ω, ∫⁻ w, ENNReal.ofReal ((w - g (Y ω)) ^ 2) ∂(κ (X ω)) ∂P := by
    unfold mmse
    have hmeas_h : Measurable (fun p : ℝ × γ => ENNReal.ofReal ((p.1 - g p.2) ^ 2)) :=
      ((measurable_fst.sub (hg_meas.comp measurable_snd)).pow_const 2).ennreal_ofReal
    calc ∫⁻ ω, ENNReal.ofReal ((W ω - g (Y ω)) ^ 2) ∂P
      _ = ∫⁻ p, ENNReal.ofReal ((p.1 - g p.2) ^ 2) ∂(P.map (fun ω => (W ω, Y ω))) :=
          (lintegral_map hmeas_h (hW.prodMk hY)).symm
      _ = ∫⁻ p, ENNReal.ofReal ((p.1 - g p.2) ^ 2) ∂(K ∘ₘ P) := by rw [hjoint]
      _ = ∫⁻ ω, ∫⁻ p, ENNReal.ofReal ((p.1 - g p.2) ^ 2) ∂(K ω) ∂P :=
          Measure.lintegral_bind K.aemeasurable hmeas_h.aemeasurable
      _ = ∫⁻ ω, ∫⁻ w, ENNReal.ofReal ((w - g (Y ω)) ^ 2) ∂(κ (X ω)) ∂P := by
          congr 1; ext ω
          simp only [K, Kernel.prod_apply, Kernel.comap_apply, Kernel.deterministic_apply]
          rw [lintegral_prod _ hmeas_h.aemeasurable]
          congr 1; ext w
          have hmw : Measurable (fun y : γ => ENNReal.ofReal ((w - g y) ^ 2)) :=
            ((measurable_const.sub hg_meas).pow_const 2).ennreal_ofReal
          exact lintegral_dirac' (Y ω) hmw
  have hX_eq : mmse P W X =
      ∫⁻ ω, ∫⁻ w, ENNReal.ofReal ((w - f (X ω)) ^ 2) ∂(κ (X ω)) ∂P := by
    unfold mmse
    have hmeas_h : Measurable (fun p : β × ℝ => ENNReal.ofReal ((p.2 - f p.1) ^ 2)) :=
      ((measurable_snd.sub (hf_meas.comp measurable_fst)).pow_const 2).ennreal_ofReal
    calc ∫⁻ ω, ENNReal.ofReal ((W ω - f (X ω)) ^ 2) ∂P
      _ = ∫⁻ p, ENNReal.ofReal ((p.2 - f p.1) ^ 2) ∂(P.map (fun ω => (X ω, W ω))) :=
          (lintegral_map hmeas_h (hX.prodMk hW)).symm
      _ = ∫⁻ p, ENNReal.ofReal ((p.2 - f p.1) ^ 2) ∂((P.map X) ⊗ₘ κ) := by
          rw [compProd_map_condDistrib hW.aemeasurable]
      _ = ∫⁻ x, ∫⁻ w, ENNReal.ofReal ((w - f x) ^ 2) ∂(κ x) ∂(P.map X) :=
          Measure.lintegral_compProd hmeas_h
      _ = ∫⁻ ω, ∫⁻ w, ENNReal.ofReal ((w - f (X ω)) ^ 2) ∂(κ (X ω)) ∂P :=
          lintegral_map (hmeas_h.lintegral_kernel_prod_right) hX
  rw [hX_eq, hY_eq]
  exact lintegral_mono fun ω => lintegral_sq_sub_mean_le (κ (X ω)) (g (Y ω))
