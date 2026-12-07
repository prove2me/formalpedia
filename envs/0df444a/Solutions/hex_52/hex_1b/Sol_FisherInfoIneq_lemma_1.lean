-- Prove2me | solution 1 for FisherInfoIneq.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-06T19:20:16.452329+00:00
-- url     : https://prove2.me/submissions/03a4cca3-a135-4fc1-b9c0-e1cae9db1d0a

import Mathlib
import Definitions.hex_ef.hex_19.Def_FisherInfoIneq_fisherInfo
import Definitions.hex_9c.hex_75.Def_FisherInfoIneq_mmse
import Theorems.hex_e6.hex_e6.Thm_FisherInfoIneq_score_sum_condExp

open MeasureTheory ProbabilityTheory Filter Set IsUnifLocDoublingMeasure
open scoped ENNReal NNReal Topology
open FisherInfoIneq

namespace FisherInfoIneqM2

lemma isACDensity_continuous {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    Continuous f := by
  have h1 : f = fun x => f 0 + ∫ t in (0 : ℝ)..x, g t := by
    ext x; have := h.2.2.2 0 x; linarith
  rw [h1]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun a b => h.2.2.1 a b) 0)

lemma isACDensity_locallyIntegrable {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    LocallyIntegrable g volume := by
  intro x
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp (h.2.2.1 (x - 1) (x + 1))

lemma isACDensity_ae_hasDerivAt {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    ∀ᵐ x ∂volume, HasDerivAt f (g x) x := by
  have hloc := isACDensity_locallyIntegrable h
  filter_upwards [(vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_average hloc] with x hx
  rw [hasDerivAt_iff_tendsto_slope]
  have hcompl : ({x}ᶜ : Set ℝ) = Iio x ∪ Ioi x := by
    ext y
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [show 𝓝[≠] x = 𝓝[Iio x ∪ Ioi x] x by rw [hcompl], nhdsWithin_union, tendsto_sup]
  constructor
  · have hleft := hx.comp (Real.tendsto_Icc_vitaliFamily_left x)
    refine hleft.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    simp only [Function.comp_apply, setAverage_eq, Real.volume_real_Icc_of_le hy.le,
      slope_def_field, smul_eq_mul]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.le,
      ← h.2.2.2 y x]
    have hne : x - y ≠ 0 := by linarith
    have hne' : y - x ≠ 0 := by linarith
    field_simp; ring
  · have hright := hx.comp (Real.tendsto_Icc_vitaliFamily_right x)
    refine hright.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    simp only [Function.comp_apply, setAverage_eq, Real.volume_real_Icc_of_le hy.le,
      slope_def_field, smul_eq_mul]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy.le,
      ← h.2.2.2 x y]
    have hne : y - x ≠ 0 := by linarith
    field_simp

lemma isACDensity_unique {μ : Measure ℝ} [IsFiniteMeasure μ] {f₁ g₁ f₂ g₂ : ℝ → ℝ}
    (h₁ : IsACDensity μ f₁ g₁) (h₂ : IsACDensity μ f₂ g₂) :
    f₁ = f₂ ∧ g₁ =ᵐ[volume] g₂ := by
  have hc₁ := isACDensity_continuous h₁
  have hc₂ := isACDensity_continuous h₂
  have hm₁ : Measurable (fun x => ENNReal.ofReal (f₁ x)) := hc₁.measurable.ennreal_ofReal
  have hm₂ : Measurable (fun x => ENNReal.ofReal (f₂ x)) := hc₂.measurable.ennreal_ofReal
  have hfin₁ : ∫⁻ x, ENNReal.ofReal (f₁ x) ∂volume ≠ ⊤ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← h₁.2.1]
    exact measure_ne_top μ Set.univ
  have hwd : volume.withDensity (fun x => ENNReal.ofReal (f₁ x)) =
      volume.withDensity (fun x => ENNReal.ofReal (f₂ x)) := by
    rw [← h₁.2.1, ← h₂.2.1]
  have hae_enn : (fun x => ENNReal.ofReal (f₁ x)) =ᵐ[volume] (fun x => ENNReal.ofReal (f₂ x)) :=
    (withDensity_eq_iff hm₁.aemeasurable hm₂.aemeasurable hfin₁).mp hwd
  have hae : f₁ =ᵐ[volume] f₂ := by
    filter_upwards [hae_enn] with x hx
    exact (ENNReal.ofReal_eq_ofReal_iff (h₁.1 x) (h₂.1 x)).mp hx
  have hf : f₁ = f₂ := (hc₁.ae_eq_iff_eq volume hc₂).mp hae
  refine ⟨hf, ?_⟩
  subst hf
  filter_upwards [isACDensity_ae_hasDerivAt h₁, isACDensity_ae_hasDerivAt h₂] with x hx₁ hx₂
  exact hx₁.unique hx₂

lemma isACDensity_score_ae_eq {μ : Measure ℝ} [IsFiniteMeasure μ] {f g : ℝ → ℝ}
    (h : IsACDensity μ f g) :
    score μ =ᵐ[volume] fun x => g x / f x := by
  have hex : ∃ f' g' : ℝ → ℝ, IsACDensity μ f' g' := ⟨f, g, h⟩
  have hspec : IsACDensity μ hex.choose hex.choose_spec.choose := hex.choose_spec.choose_spec
  obtain ⟨hf, hg⟩ := isACDensity_unique hspec h
  have hscore : score μ = fun x => hex.choose_spec.choose x / hex.choose x := by
    unfold score; rw [dif_pos hex]
  rw [hscore]
  filter_upwards [hg] with x hx
  rw [hx, congrFun hf x]

lemma isACDensity_ae_of_volume_ae {μ : Measure ℝ} {f g : ℝ → ℝ} (h : IsACDensity μ f g)
    {p : ℝ → Prop} (hp : ∀ᵐ x ∂volume, p x) : ∀ᵐ x ∂μ, p x := by
  rw [h.2.1]
  exact (withDensity_absolutelyContinuous volume _).ae_le hp

lemma fisherInfo_eq_lintegral_score_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    {f g : ℝ → ℝ} (h : IsACDensity μ f g) :
    fisherInfo μ = ∫⁻ x, ENNReal.ofReal ((score μ x) ^ 2) ∂μ := by
  have hfi_eq : fisherInfo μ = ∫⁻ x, ENNReal.ofReal (g x ^ 2 / f x) ∂volume := by
    unfold fisherInfo
    refine le_antisymm ?_ ?_
    · exact iInf_le_of_le f (iInf_le_of_le g (iInf_le _ h))
    · refine le_iInf fun f' => le_iInf fun g' => le_iInf fun h' => ?_
      obtain ⟨hf, hg⟩ := isACDensity_unique h' h
      refine le_of_eq (lintegral_congr_ae ?_)
      filter_upwards [hg] with x hx
      rw [hf, hx]
  rw [hfi_eq]
  have hscore_μ : score μ =ᵐ[μ] fun x => g x / f x :=
    isACDensity_ae_of_volume_ae h (isACDensity_score_ae_eq h)
  have hcongr : ∫⁻ x, ENNReal.ofReal ((score μ x) ^ 2) ∂μ =
      ∫⁻ x, ENNReal.ofReal ((g x / f x) ^ 2) ∂μ :=
    lintegral_congr_ae (hscore_μ.mono fun x hx => by dsimp only; rw [hx])
  rw [hcongr, h.2.1]
  have hcf : Continuous f := isACDensity_continuous h
  have hgf_ae : AEMeasurable (fun x => ENNReal.ofReal ((g x / f x) ^ 2)) volume := by
    have hm_g : AEStronglyMeasurable g volume := (isACDensity_locallyIntegrable h).aestronglyMeasurable
    have hmul : AEStronglyMeasurable (fun x => (g x * (f x)⁻¹) ^ 2) volume :=
      (hm_g.mul hcf.measurable.inv.aestronglyMeasurable).pow 2
    have hdiv : AEStronglyMeasurable (fun x => (g x / f x) ^ 2) volume := by
      simpa [div_eq_mul_inv] using hmul
    exact hdiv.aemeasurable.ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul₀ hcf.measurable.ennreal_ofReal.aemeasurable hgf_ae]
  congr 1; ext x
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (h.1 x)]
  congr 1
  by_cases hfx : f x = 0
  · simp [hfx]
  · field_simp

lemma gaussianReal_isACDensity (v : ℝ≥0) (hv : v ≠ 0) :
    IsACDensity (gaussianReal 0 v) (gaussianPDFReal 0 v)
      (fun x => -(x / (v : ℝ)) * gaussianPDFReal 0 v x) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hderiv : ∀ x : ℝ, HasDerivAt (gaussianPDFReal 0 v)
      (-(x / (v : ℝ)) * gaussianPDFReal 0 v x) x := by
    intro x
    have hdef : gaussianPDFReal 0 v = fun y => (√(2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(y ^ 2) / (2 * (v : ℝ))) := by
      ext y; simp [gaussianPDFReal_def]
    rw [hdef]
    have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * (v : ℝ))) (-(x / (v : ℝ))) x := by
      have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
        simpa using hasDerivAt_pow 2 x
      have hneg : HasDerivAt (fun y : ℝ => -(y ^ 2) / (2 * (v : ℝ))) (-(2 * x) / (2 * (v : ℝ))) x :=
        hsq.neg.div_const (2 * (v : ℝ))
      have heq : -(2 * x) / (2 * (v : ℝ)) = -(x / (v : ℝ)) := by
        rw [neg_div, mul_div_mul_left _ _ two_ne_zero]
      exact heq ▸ hneg
    have h2 : HasDerivAt (fun y : ℝ => (√(2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(y ^ 2) / (2 * (v : ℝ))))
        ((√(2 * Real.pi * (v : ℝ)))⁻¹ * (Real.exp (-(x ^ 2) / (2 * (v : ℝ))) * -(x / (v : ℝ)))) x :=
      (h1.exp).const_mul (√(2 * Real.pi * (v : ℝ)))⁻¹
    have heq2 : (√(2 * Real.pi * (v : ℝ)))⁻¹ *
        (Real.exp (-(x ^ 2) / (2 * (v : ℝ))) * -(x / (v : ℝ))) =
        -(x / (v : ℝ)) * ((√(2 * Real.pi * (v : ℝ)))⁻¹ * Real.exp (-(x ^ 2) / (2 * (v : ℝ)))) := by
      ring
    exact heq2 ▸ h2
  have hcont_g : Continuous (fun x => -(x / (v : ℝ)) * gaussianPDFReal 0 v x) := by
    have hcont_f : Continuous (gaussianPDFReal 0 v) := by
      have hdef : gaussianPDFReal 0 v = fun y => (√(2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(y ^ 2) / (2 * (v : ℝ))) := by
        ext y; simp [gaussianPDFReal_def]
      rw [hdef]; fun_prop
    fun_prop
  refine ⟨fun x => gaussianPDFReal_nonneg 0 v x, ?_, fun a b => hcont_g.intervalIntegrable a b,
    fun a b => ?_⟩
  · rw [gaussianReal_of_var_ne_zero 0 hv]
    rfl
  · exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hcont_g.intervalIntegrable a b)).symm

end FisherInfoIneqM2

open FisherInfoIneqM2

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N W : Ω → ℝ) (hN : Measurable N) (hW : Measurable W) (hind : IndepFun N W P)
    (v : ℝ≥0) (hv : v ≠ 0) (hWlaw : P.map W = gaussianReal 0 v) :
    mmse P N (N + W) ≤ (v : ℝ≥0∞) ∧
    fisherInfo (P.map (N + W)) = (1 / (v : ℝ≥0∞) ^ 2) * ((v : ℝ≥0∞) - mmse P N (N + W)) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
  set X : Ω → ℝ := N + W
  have hX : Measurable X := hN.add hW
  have : IsProbabilityMeasure (P.map W) := Measure.isProbabilityMeasure_map hW.aemeasurable
  have : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX.aemeasurable
  -- Gaussian AC density and score for W
  have hAC_W : IsACDensity (P.map W) (gaussianPDFReal 0 v)
      (fun x => -(x / (v : ℝ)) * gaussianPDFReal 0 v x) := by
    rw [hWlaw]; exact gaussianReal_isACDensity v hv
  have hscore_W_vol : score (P.map W) =ᵐ[volume] fun x => -(x / (v : ℝ)) := by
    filter_upwards [isACDensity_score_ae_eq hAC_W] with x hx
    rw [hx, mul_div_cancel_right₀ _ (gaussianPDFReal_pos 0 v x hv).ne']
  have hscore_W_P : (fun ω => score (P.map W) (W ω)) =ᵐ[P] fun ω => -(v : ℝ)⁻¹ * W ω := by
    have h0 : score (P.map W) =ᵐ[volume] fun x => -(v : ℝ)⁻¹ * x := by
      filter_upwards [hscore_W_vol] with x hx
      rw [hx]; ring
    exact ae_of_ae_map hW.aemeasurable (isACDensity_ae_of_volume_ae hAC_W h0)
  -- L2 properties and second moment of W
  have hW_memLp2 : MemLp W 2 P := by
    have h1 : MemLp (id : ℝ → ℝ) 2 (P.map W) := by
      rw [hWlaw]; exact memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff h1.aestronglyMeasurable hW.aemeasurable).mp h1
  have hW_int : Integrable W P := hW_memLp2.integrable one_le_two
  have hW_sq_int : Integrable (fun ω => W ω ^ 2) P := hW_memLp2.integrable_sq
  have hW_sq_val : ∫ ω, W ω ^ 2 ∂P = (v : ℝ) := by
    have h1 : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
      have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v)
      rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hvar
      simpa using hvar
    have hmq : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (P.map W) := by fun_prop
    rw [← h1, ← hWlaw, ← integral_map hW.aemeasurable hmq]
  have hρ_W_int : Integrable (fun ω => score (P.map W) (W ω)) P :=
    (hW_int.const_mul (-(v : ℝ)⁻¹)).congr (hscore_W_P.mono fun _ h => h.symm)
  -- Apply M1 (score_sum_condExp) to (W, N)
  have hM1 := FisherInfoIneq.score_sum_condExp P W N hW hN hind.symm ⟨_, _, hAC_W⟩ hρ_W_int
  have hWN_eq : W + N = X := add_comm W N
  rw [hWN_eq] at hM1
  obtain ⟨⟨fX, gX, hAC_X⟩, hscore_X_cond⟩ := hM1
  -- Conditional expectation Z = P[W | σ(X)]
  set Z : Ω → ℝ := P[W | MeasurableSpace.comap X inferInstance]
  have hscore_X_Z : (fun ω => score (P.map X) (X ω)) =ᵐ[P] fun ω => -(v : ℝ)⁻¹ * Z ω := by
    have h1 : (fun ω => score (P.map X) (X ω)) =ᵐ[P]
        P[fun ω => score (P.map W) (W ω) | MeasurableSpace.comap X inferInstance] := by
      refine hscore_X_cond.mono fun ω hω => ?_
      simpa [X, add_comm] using hω
    have h2 : P[fun ω => score (P.map W) (W ω) | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        P[fun ω => -(v : ℝ)⁻¹ * W ω | MeasurableSpace.comap X inferInstance] :=
      condExp_congr_ae hscore_W_P
    have h3 : P[fun ω => -(v : ℝ)⁻¹ * W ω | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        fun ω => -(v : ℝ)⁻¹ * Z ω :=
      condExp_smul (-(v : ℝ)⁻¹) W (MeasurableSpace.comap X inferInstance)
    exact (h1.trans h2).trans h3
  -- Relate mmse P N X to mmse P W X without needing Integrable N
  have hmmse_eq : mmse P N X = ∫⁻ ω, ENNReal.ofReal ((W ω - Z ω) ^ 2) ∂P := by
    set κW : Kernel ℝ ℝ := condDistrib W X P
    set K : Kernel ℝ ℝ :=
      ((Kernel.deterministic (id : ℝ → ℝ) measurable_id) ×ₖ κW).map (fun p : ℝ × ℝ => p.1 - p.2)
    have hK_apply : ∀ x : ℝ, K x = (κW x).map (fun w => x - w) := by
      intro x
      have hm_sub : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := by fun_prop
      rw [Kernel.map_apply _ hm_sub, Kernel.prod_apply, Kernel.deterministic_apply]
      ext s hs
      have hms : Measurable (fun w : ℝ => x - w) := by fun_prop
      rw [Measure.map_apply hm_sub hs, Measure.map_apply hms hs]
      rw [← lintegral_indicator_one (hm_sub hs),
        lintegral_prod _ (measurable_one.indicator (hm_sub hs)).aemeasurable]
      dsimp only [id_eq]
      rw [lintegral_dirac' x ((measurable_one.indicator (hm_sub hs)).lintegral_prod_right')]
      rw [← lintegral_indicator_one (hms hs)]
      rfl
    have hcompProd_N : P.map (fun ω => (X ω, N ω)) = (P.map X) ⊗ₘ K := by
      ext E hE
      rw [Measure.compProd_apply hE, Measure.map_apply (hX.prodMk hN) hE]
      let φ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.1 - p.2)
      have hφ : Measurable φ := measurable_fst.prodMk (measurable_fst.sub measurable_snd)
      have hpre : (fun ω => (X ω, N ω)) ⁻¹' E = (fun ω => (X ω, W ω)) ⁻¹' (φ ⁻¹' E) := by
        ext ω; simp [φ, X]
      rw [hpre, ← Measure.map_apply (hX.prodMk hW) (hφ hE),
        ← compProd_map_condDistrib hW.aemeasurable, ← lintegral_indicator_one (hφ hE),
        Measure.lintegral_compProd (measurable_one.indicator (hφ hE))]
      congr 1; ext x
      have hms : Measurable (fun w : ℝ => x - w) := by fun_prop
      rw [hK_apply x, Measure.map_apply hms (measurable_prodMk_left hE),
        ← lintegral_indicator_one (hms (measurable_prodMk_left hE))]
      rfl
    have hcondN_ae : condDistrib N X P =ᵐ[P.map X] K :=
      condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hX hN hcompProd_N
    have hW_cond_int : ∀ᵐ x ∂(P.map X), Integrable (fun w : ℝ => w) (κW x) := by
      have h1 : Integrable (fun p : ℝ × ℝ => p.2) (P.map (fun ω => (X ω, W ω))) :=
        (integrable_map_measure measurable_snd.aestronglyMeasurable
          (hX.prodMk hW).aemeasurable).mpr hW_int
      exact h1.condDistrib_ae_map hW.aemeasurable
    have hmean_ae : ∀ᵐ x ∂(P.map X),
        ∫ n, n ∂(condDistrib N X P x) = x - ∫ w, w ∂(κW x) := by
      filter_upwards [hcondN_ae, hW_cond_int] with x hx hint
      have hms : Measurable (fun w : ℝ => x - w) := by fun_prop
      rw [hx, hK_apply x, show (∫ n, n ∂((κW x).map (fun w => x - w))) =
          ∫ n, id n ∂((κW x).map (fun w => x - w)) from rfl,
        integral_map hms.aemeasurable aestronglyMeasurable_id]
      change ∫ w, (x - w) ∂(κW x) = x - ∫ w, w ∂(κW x)
      rw [integral_sub (integrable_const x) hint, integral_const, probReal_univ, one_smul]
    have hmean_P : ∀ᵐ ω ∂P,
        ∫ n, n ∂(condDistrib N X P (X ω)) = X ω - ∫ w, w ∂(κW (X ω)) :=
      ae_of_ae_map hX.aemeasurable hmean_ae
    have hZ_ae : Z =ᵐ[P] fun ω => ∫ w, w ∂(κW (X ω)) :=
      condExp_ae_eq_integral_condDistrib' hX hW_int
    unfold mmse
    refine lintegral_congr_ae ?_
    filter_upwards [hmean_P, hZ_ae] with ω hω hZω
    rw [hω, ← hZω]
    have hsub : N ω - (X ω - Z ω) = -(W ω - Z ω) := by simp [X]; ring
    rw [hsub, neg_sq]
  -- L2 Pythagorean identity for W and Z = P[W | σ(X)]
  have hZ_memLp2 : MemLp Z 2 P := hW_memLp2.condExp one_le_two
  have hZ_int : Integrable Z P := hZ_memLp2.integrable one_le_two
  have hZ_sq_int : Integrable (fun ω => Z ω ^ 2) P := hZ_memLp2.integrable_sq
  have hWZ_memLp2 : MemLp (fun ω => W ω - Z ω) 2 P := hW_memLp2.sub hZ_memLp2
  have hWZ_int : Integrable (fun ω => W ω - Z ω) P := hWZ_memLp2.integrable one_le_two
  have hWZ_sq_int : Integrable (fun ω => (W ω - Z ω) ^ 2) P := hWZ_memLp2.integrable_sq
  have hcross_int : Integrable (fun ω => (W ω - Z ω) * Z ω) P :=
    hWZ_memLp2.integrable_mul hZ_memLp2
  have horth : ∫ ω, (W ω - Z ω) * Z ω ∂P = 0 := by
    have hsm_Z : StronglyMeasurable[MeasurableSpace.comap X inferInstance] Z :=
      stronglyMeasurable_condExp
    have hcm : P[fun ω => (W ω - Z ω) * Z ω | MeasurableSpace.comap X inferInstance] =ᵐ[P]
        P[fun ω => W ω - Z ω | MeasurableSpace.comap X inferInstance] * Z :=
      condExp_mul_of_stronglyMeasurable_right hsm_Z hcross_int hWZ_int
    have hzero_cond : P[fun ω => W ω - Z ω | MeasurableSpace.comap X inferInstance] =ᵐ[P] 0 := by
      have hsub := condExp_sub hW_int hZ_int (MeasurableSpace.comap X inferInstance)
      have hZZ : P[Z | MeasurableSpace.comap X inferInstance] = Z :=
        condExp_of_stronglyMeasurable hX.comap_le hsm_Z hZ_int
      filter_upwards [hsub] with ω hω
      change P[W - Z | MeasurableSpace.comap X inferInstance] ω = 0
      rw [hω, Pi.sub_apply, hZZ, sub_self]
    calc ∫ ω, (W ω - Z ω) * Z ω ∂P
      _ = ∫ ω, P[fun ω => (W ω - Z ω) * Z ω | MeasurableSpace.comap X inferInstance] ω ∂P :=
          (integral_condExp hX.comap_le).symm
      _ = ∫ ω, (P[fun ω => W ω - Z ω | MeasurableSpace.comap X inferInstance] * Z) ω ∂P :=
          integral_congr_ae hcm
      _ = ∫ ω, (0 : ℝ) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hzero_cond] with ω hω
          simp [Pi.mul_apply, hω]
      _ = 0 := integral_zero _ _
  have hpyth : (v : ℝ) = (∫ ω, (W ω - Z ω) ^ 2 ∂P) + (∫ ω, Z ω ^ 2 ∂P) := by
    rw [← hW_sq_val]
    have hrew : (fun ω => W ω ^ 2) =
        fun ω => ((W ω - Z ω) ^ 2 + 2 * ((W ω - Z ω) * Z ω)) + Z ω ^ 2 := by
      ext ω; ring
    have h2cross : Integrable (fun ω => 2 * ((W ω - Z ω) * Z ω)) P := hcross_int.const_mul 2
    have hsum1 : Integrable (fun ω => (W ω - Z ω) ^ 2 + 2 * ((W ω - Z ω) * Z ω)) P :=
      hWZ_sq_int.add h2cross
    rw [hrew, integral_add hsum1 hZ_sq_int, integral_add hWZ_sq_int h2cross,
      integral_const_mul, horth, mul_zero, add_zero]
  have hmmse_ofReal : mmse P N X = ENNReal.ofReal (∫ ω, (W ω - Z ω) ^ 2 ∂P) := by
    rw [hmmse_eq, ← ofReal_integral_eq_lintegral_ofReal hWZ_sq_int
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  have hZ_sq_nonneg : 0 ≤ ∫ ω, Z ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hWZ_sq_nonneg : 0 ≤ ∫ ω, (W ω - Z ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hle_real : ∫ ω, (W ω - Z ω) ^ 2 ∂P ≤ (v : ℝ) := by linarith
  have hle_enn : mmse P N X ≤ (v : ℝ≥0∞) := by
    rw [hmmse_ofReal, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hle_real
  refine ⟨hle_enn, ?_⟩
  -- Compute fisherInfo (P.map X)
  have hfi : fisherInfo (P.map X) = ENNReal.ofReal ((v : ℝ)⁻¹ ^ 2 * ∫ ω, Z ω ^ 2 ∂P) := by
    rw [fisherInfo_eq_lintegral_score_sq hAC_X]
    have hscore_ae : AEMeasurable (fun x => ENNReal.ofReal ((score (P.map X) x) ^ 2)) (P.map X) := by
      have h1 : score (P.map X) =ᵐ[P.map X] fun x => gX x / fX x :=
        isACDensity_ae_of_volume_ae hAC_X (isACDensity_score_ae_eq hAC_X)
      have hcX : Continuous fX := isACDensity_continuous hAC_X
      have h2 : AEStronglyMeasurable (fun x => (gX x * (fX x)⁻¹) ^ 2) volume :=
        ((isACDensity_locallyIntegrable hAC_X).aestronglyMeasurable.mul
          hcX.measurable.inv.aestronglyMeasurable).pow 2
      have h3 : AEStronglyMeasurable (fun x => (gX x / fX x) ^ 2) (P.map X) := by
        rw [hAC_X.2.1]
        exact (by simpa [div_eq_mul_inv] using h2 :
          AEStronglyMeasurable (fun x => (gX x / fX x) ^ 2) volume).mono_ac
          (withDensity_absolutelyContinuous _ _)
      exact (h3.congr (h1.mono fun x hx => by rw [hx])).aemeasurable.ennreal_ofReal
    rw [lintegral_map' hscore_ae hX.aemeasurable]
    have hcongr : ∫⁻ ω, ENNReal.ofReal ((score (P.map X) (X ω)) ^ 2) ∂P =
        ∫⁻ ω, ENNReal.ofReal ((v : ℝ)⁻¹ ^ 2 * Z ω ^ 2) ∂P := by
      refine lintegral_congr_ae ?_
      filter_upwards [hscore_X_Z] with ω hω
      rw [hω]; congr 1; ring
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hZ_sq_int.const_mul _)
      (Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      integral_const_mul]
  have hsub_enn : (v : ℝ≥0∞) - mmse P N X = ENNReal.ofReal (∫ ω, Z ω ^ 2 ∂P) := by
    rw [hmmse_ofReal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_sub _ hWZ_sq_nonneg]
    congr 1; linarith
  rw [hfi, hsub_enn]
  rw [ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1
  rw [one_div, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_pow (inv_nonneg.mpr hv_pos.le),
    ENNReal.ofReal_inv_of_pos hv_pos, ENNReal.inv_pow]
