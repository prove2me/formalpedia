-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianHighGameOriginalPV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T03:21:33.807877+00:00
-- url     : https://prove2.me/submissions/9b4b3dd4-218f-40ad-a364-afd9676e2e1c

import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
import Theorems.hex_de.hex_8e.Thm_Kyprianou_Ch09_B1_sourceRussianBVIntegrableEnvelopeV1
import Theorems.hex_eb.hex_95.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedRewardAEMeasurableV1
import Definitions.hex_82.hex_14.Def_Kyprianou_Ch09_SourceValues
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Theorems.hex_93.hex_40.Thm_Kyprianou_Ch09_B1_sourceRussianScaleZBasicV1
import Theorems.hex_45.hex_51.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedStateLawV1
import Theorems.hex_75.hex_c6.Thm_Kyprianou_Ch09_B1_sourceRussianStoppedKernelFactorV1
import Theorems.hex_cb.hex_4a.Thm_Kyprianou_Ch09_B1_sourceRussianNoPriorRewardV1
import Theorems.hex_e3.hex_05.Thm_Kyprianou_Ch09_B1_sourceFirstDrawdownContactBVV1
import Theorems.hex_a5.hex_26.Thm_Kyprianou_Ch09_B1_sourceRussianHighGameFromTailV1
import Theorems.hex_ba.hex_be.Thm_Kyprianou_Ch09_B1_sourceBVGoodPathsV1
import Mathlib.Probability.Distributions.Exponential
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09 Kyprianou.Ch09.B1

private theorem privateRussianRewardIntegrable {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω)) (X : ℝ≥0 → Ω → ℝ)
    (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (J : Measure ℝ) (q x : ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hq : ψ 1 < q) (hq0 : 0 ≤ q) (hx : 0 ≤ x) :
    ∀ τ, AdmissibleStop F τ → Integrable (russianGain X q x τ) P := by
  obtain ⟨B,hBi,hBd⟩ := sourceRussianBVIntegrableEnvelopeV1 P X ψ d S J q x hBV hq hq0
  intro τ hτ
  have hM := sourceRussianStoppedRewardAEMeasurableV1 P F X ψ d S J q x hX hBV hx τ hτ
  apply Integrable.mono' hBi hM.aestronglyMeasurable
  filter_upwards [hBd] with w hw
  have hg : 0 ≤ russianGain X q x τ w := by
    unfold russianGain
    split
    · rfl
    · exact Real.exp_nonneg _
  rw [Real.norm_of_nonneg hg]
  exact hw τ

private theorem privateRussianTailBounds {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q x z : ℝ) (W : ℝ → ℝ) (hZ : ∀ y, 1 ≤ scaleZ q W y)
    (ν : Measure ℝ) (K : Ω → ℝ → ℝ≥0∞) (τs : Ω → WithTop ℝ≥0)
    (hτs : AdmissibleFiniteStop P F τs)
    (hI : ∀ τ, AdmissibleFiniteStop P F τ → Integrable (russianGain X q x τ) P) :
    let v := Real.exp x * scaleZ q W (z-x)
    let C := fun (τ : Ω → WithTop ℝ≥0) (w : Ω) =>
      russianGain X q x τ w * scaleZ q W
        (z - (max x (pathSupAt X (τ w) w) - X ((τ w).untopD 0) w))
    let Tail := fun (τ : Ω → WithTop ℝ≥0) =>
      ∫⁻ w, ∫⁻ t in Ioi ((τ w).untopD (0 : ℝ≥0)).val, K w t ∂ν ∂P
    (∀ τ, AdmissibleFiniteStop P F τ → AEMeasurable (C τ) P ∧
      Tail τ = ∫⁻ w, ENNReal.ofReal (C τ w) ∂P) →
    (∫⁻ w, ∫⁻ t, K w t ∂ν ∂P) = ENNReal.ofReal v →
    (∀ᵐ w ∂P, (∫⁻ t in Ioi ((τs w).untopD (0 : ℝ≥0)).val, K w t ∂ν) =
      ∫⁻ t, K w t ∂ν) →
    (∀ τ, AdmissibleFiniteStop P F τ → (∫ w, russianGain X q x τ w ∂P) ≤ v) ∧
      (∀ τ, AdmissibleFiniteStop P F τ → (∀ᵐ w ∂P, τ w ≤ τs w) →
        Integrable (C τ) P ∧ (∫ w, C τ w ∂P) = v) := by
  intro v C Tail hFact hFull hBefore
  have hv : 0 ≤ v := mul_nonneg (Real.exp_nonneg _) (zero_le_one.trans (hZ _))
  have hG (τ : Ω → WithTop ℝ≥0) (w : Ω) : 0 ≤ russianGain X q x τ w := by
    unfold russianGain
    split
    · rfl
    · exact Real.exp_nonneg _
  have hC0 (τ : Ω → WithTop ℝ≥0) (w : Ω) : 0 ≤ C τ w :=
    mul_nonneg (hG τ w) (zero_le_one.trans (hZ _))
  have hUp (τ : Ω → WithTop ℝ≥0) : Tail τ ≤ ∫⁻ w, ∫⁻ t, K w t ∂ν ∂P :=
    lintegral_mono (fun w => setLIntegral_le_lintegral _ _)
  have hCI (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleFiniteStop P F τ) :
      Integrable (C τ) P := by
    apply (lintegral_ofReal_ne_top_iff_integrable (hFact τ hτ).1.aestronglyMeasurable
      (ae_of_all P (hC0 τ))).1
    rw [← (hFact τ hτ).2]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((hUp τ).trans_eq hFull)
  have he (τ : Ω → WithTop ℝ≥0) (hτ : AdmissibleFiniteStop P F τ) :
      ENNReal.ofReal (∫ w, C τ w ∂P) = Tail τ := by
    rw [ofReal_integral_eq_lintegral_ofReal (hCI τ hτ) (ae_of_all P (hC0 τ)), (hFact τ hτ).2]
  constructor
  · intro τ hτ
    have hDom : ∀ w, russianGain X q x τ w ≤ C τ w :=
      fun w => le_mul_of_one_le_right (hG τ w) (hZ _)
    exact (integral_mono (hI τ hτ) (hCI τ hτ) hDom).trans
      ((ENNReal.ofReal_le_ofReal_iff hv).1 ((he τ hτ).trans_le ((hUp τ).trans_eq hFull)))
  · intro τ hτ hLe
    refine ⟨hCI τ hτ, ?_⟩
    have hBefore' : ∀ᵐ w ∂P, (∫⁻ t in Ioi ((τ w).untopD (0 : ℝ≥0)).val, K w t ∂ν) =
        ∫⁻ t, K w t ∂ν := by
      filter_upwards [hBefore,hLe,hτ.2,hτs.2] with w hw hww hfin hsfin
      apply le_antisymm (setLIntegral_le_lintegral _ _)
      rw [← hw]
      have hnn : (τ w).untopD 0 ≤ (τs w).untopD 0 := by
        obtain ⟨a,ha⟩ := WithTop.ne_top_iff_exists.mp hfin
        obtain ⟨b,hb⟩ := WithTop.ne_top_iff_exists.mp hsfin
        simpa only [← ha,← hb,WithTop.untopD_coe,WithTop.coe_le_coe] using hww
      exact lintegral_mono' (Measure.restrict_mono
        (Ioi_subset_Ioi (NNReal.coe_le_coe.mpr hnn)) le_rfl) le_rfl
    have hT := (he τ hτ).trans ((lintegral_congr_ae hBefore').trans hFull)
    have hR := congrArg ENNReal.toReal hT
    simpa only [ENNReal.toReal_ofReal (integral_nonneg (hC0 τ)), ENNReal.toReal_ofReal hv] using hR

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (J : Measure ℝ) (q x z δ : ℝ) (W : ℝ → ℝ)
    (hX : SourceModel P X F) (hBV : IsBVNegativeLevy P X ψ d S J)
    (hq : ψ 1 < q) (hq0 : 0 < q) (hx : 0 ≤ x) (hδ : 0 ≤ δ) (hW : IsScale ψ q W)
    (hPrem : ∀ y ≥ 0, Real.exp y * scaleZ q W (z-y) ≤ Real.exp y + δ)
    (H : (ℝ × (ℝ≥0 → ℝ)) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (hH : ∀ (f : ℝ≥0 → ℝ), f 0 = 0 →
      (∀ t, ContinuousWithinAt f (Ici t) t) →
      (∀ t, BddAbove (f '' Icc 0 t)) →
      ∀ (a t : ℝ),
        let u := Real.toNNReal t
        let M := max a (sSup (f '' Icc 0 u))
        H ((a,f),t) = if z < M - f u then ENNReal.ofReal (Real.exp M) else 0)
    (hFresh : ∀ a ≥ 0,
      (∫⁻ f, ∫⁻ t, H ((a,f),t) ∂expMeasure q ∂(P.map (fun w s => X s w))) =
        ENNReal.ofReal (Real.exp a * scaleZ q W (z-a)))
    (hτ : AdmissibleFiniteStop P F (firstStrictReflectedAbove X x z)) :
    russianGameValue P F X q x δ = Real.exp x * scaleZ q W (z-x) ∧
      RussianGameSaddle P F X q x δ (firstStrictReflectedAbove X x z) (fun _ => ⊤) := by
  let τs := firstStrictReflectedAbove X x z
  let K := fun w t => H ((x,fun s => X s w),t)
  obtain ⟨hXm,hGood⟩ := sourceBVGoodPathsV1 P F X ψ d S J hX hBV
  obtain ⟨hZc,_,hZp⟩ := sourceRussianScaleZBasicV1 q W hq0.le hW.2.2.1 hW.2.1
  have hHit := sourceFirstDrawdownContactBVV1 P F X ψ d S J x z hX hBV hτ.2
  have hI := privateRussianRewardIntegrable P F X ψ d S J q x hX hBV hq hq0.le hx
  have hCase (τ : Ω → WithTop ℝ≥0) (ht : AdmissibleFiniteStop P F τ) := by
    obtain ⟨hU,hV,hLaw⟩ := sourceRussianStoppedStateLawV1 P F X ψ d S J x hx hX hBV τ ht
    exact sourceRussianStoppedKernelFactorV1 P X τ ht.2 q x z W hq0 hZc hXm hGood H hHm hH
      hU hV hLaw hFresh
  have hMeas (τ : Ω → WithTop ℝ≥0) (ht : AdmissibleFiniteStop P F τ) :
      Measurable (fun w => X ((τ w).untopD 0) w) :=
    (sourceRussianStoppedStateLawV1 P F X ψ d S J x hx hX hBV τ ht).1.snd.fst
  haveI : IsProbabilityMeasure (expMeasure q) := isProbabilityMeasure_expMeasure hq0
  have hL : Measurable (fun f => ∫⁻ t, H ((x,f),t) ∂expMeasure q) :=
    (hHm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
  have hFull : (∫⁻ w, ∫⁻ t, K w t ∂expMeasure q ∂P) =
      ENNReal.ofReal (Real.exp x * scaleZ q W (z-x)) := by
    have he := hFresh x hx
    rw [lintegral_map hL (measurable_pi_lambda _ hXm)] at he
    exact he
  have hBefore : ∀ᵐ w ∂P,
      (∫⁻ t in Ioi ((τs w).untopD (0 : ℝ≥0)).val, K w t ∂expMeasure q) =
        ∫⁻ t, K w t ∂expMeasure q := by
    filter_upwards [hτ.2,hGood] with w hw hg
    let T := (τs w).untopD 0
    have he : τs w = (T : WithTop ℝ≥0) := by
      change τs w = (↑((τs w).untopD (0 : ℝ≥0)) : WithTop ℝ≥0)
      lift τs w to ℝ≥0 using hw with n
      rfl
    exact sourceRussianNoPriorRewardV1 X w q x z hq0 T he (K w)
      (fun t _ => hH (fun s => X s w) hg.1 hg.2.1 hg.2.2 x t)
  obtain ⟨hU,hL⟩ := privateRussianTailBounds P F X q x z W hZp (expMeasure q)
    K τs hτ (fun τ hh => hI τ hh.1) hCase hFull hBefore
  exact sourceRussianHighGameFromTailV1 P F X q x z δ W hq0.le hδ hW.2.2.1 hW.2.1 hPrem
    (hGood.mono fun _ hw => hw.2.2) τs hτ hHit hI hMeas hU hL
